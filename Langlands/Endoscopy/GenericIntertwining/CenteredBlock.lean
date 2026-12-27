import Langlands.Endoscopy.GenericIntertwining.ConjugateKernels
import Langlands.WeilDeligne.BlockDualProof
import Langlands.Weil.Representation.UnitaryProof

/-! # Conjugate duality of centered special blocks -/

noncomputable section
open scoped ComplexConjugate TensorProduct
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization

open Langlands.LocalFactor CommonClosure CommonClosureSpectral CommonClosureWeilDeligne
open WeilDeligneRepresentation
universe u v

namespace ConjugatePairEquiv
variable {G : Type*} [Group G] {ν : G →* ℂˣ}

private def coordinates (m : ℕ) : (Fin m → ℂ) ≃ₗ⋆[ℂ] (Fin m → ℂ) where
  toFun x j := conj (x j)
  invFun x j := conj (x j)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp

private theorem coordinates_raising (m : ℕ) (w : Fin m → ℂ) :
    coordinates m (Special.raising ℂ m w) = Special.raising ℂ m (coordinates m w) := by
  funext j
  change conj (Special.raising ℂ m w j) = _
  rw [Special.raising_apply, Special.raising_apply]
  split
  · rfl
  · exact map_zero _

private theorem coordinates_action (hν : ∀ g, conj (ν g : ℂ) = ν g)
    (m : ℕ) (g : G) (w : Fin m → ℂ) :
    coordinates m (Special.action ν m g w) = Special.action ν m g (coordinates m w) := by
  funext j
  change conj ((ν g : ℂ) ^ j.val * w j) = (ν g : ℂ) ^ j.val * conj (w j)
  rw [map_mul, map_pow, hν]

private theorem tensor_intertwining {M N P : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup P] [Module ℂ P]
    (e : (M ⊗[ℂ] N) ≃ₗ⋆[ℂ] P) (a : Module.End ℂ (M ⊗[ℂ] N)) (b : Module.End ℂ P)
    (h : ∀ x w, e (a (x ⊗ₜ[ℂ] w)) = b (e (x ⊗ₜ[ℂ] w))) (v : M ⊗[ℂ] N) :
    e (a v) = b (e v) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x w => exact h x w

/-- Transport a Weil intertwiner through the full special block, including raising monodromy. -/
def onBlock {σ τ : FiniteRepresentation ℂ G} (hν : ∀ g, conj (ν g : ℂ) = ν g)
    (e : σ ≃ₗ⋆[ℂ] τ) (he : ∀ g x, e (σ.representation g x) = τ.representation g (e x))
    (m : ℕ) : ConjugatePairEquiv (block ν σ m) (block ν τ m) where
  equiv := TensorProduct.congr e (coordinates m)
  action g x := by
    refine tensor_intertwining (TensorProduct.congr e (coordinates m))
      ((block ν σ m).representation g) ((block ν τ m).representation g) ?_ x
    intro v w
    change TensorProduct.congr e (coordinates m)
      (σ.representation g v ⊗ₜ[ℂ] Special.action ν m g w) =
      τ.representation g (e v) ⊗ₜ[ℂ] Special.action ν m g (coordinates m w)
    rw [TensorProduct.congr_tmul, he, coordinates_action hν]
  monodromy x := by
    refine tensor_intertwining (TensorProduct.congr e (coordinates m))
      (block ν σ m).monodromy (block ν τ m).monodromy ?_ x
    intro v w
    exact (congrArg (TensorProduct.congr e (coordinates m)) (block_monodromy_tmul ν σ m v w)).trans
      ((congrArg (fun z => e v ⊗ₜ[ℂ] z) (coordinates_raising m w)).trans
        (block_monodromy_tmul ν τ m (e v) (coordinates m w)).symm)

private theorem unitary_riesz (σ : FiniteRepresentation ℂ G) (hu : σ.IsUnitary) :
    ∃ e : σ ≃ₗ⋆[ℂ] Module.Dual ℂ σ,
      ∀ g x y, e (σ.representation g x) y = e x (σ.representation g⁻¹ y) := by
  obtain ⟨h, hh⟩ := hu
  let := h
  let : NormedAddCommGroup σ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ σ := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ σ)
  let : CompleteSpace σ := FiniteDimensional.complete ℂ σ
  let e := (InnerProductSpace.toDual ℂ σ).toLinearEquiv.trans
    (LinearMap.toContinuousLinearMap : Module.Dual ℂ σ ≃ₗ[ℂ] StrongDual ℂ σ).symm
  refine ⟨e, fun g x y => ?_⟩
  change h.inner (σ.representation g x) y = h.inner x (σ.representation g⁻¹ y)
  simpa only [Representation.self_inv_apply] using hh g x (σ.representation g⁻¹ y)

/-- The centering condition is a norm-square identity on the twisting character.
The dual block contributes exactly the power `1-m`. -/
def centered (σ : FiniteRepresentation ℂ G) (hu : σ.IsUnitary) (m : ℕ)
    (χ : G →* ℂˣ) (hν : ∀ g, conj (ν g : ℂ) = ν g)
    (hχ : ∀ g, conj (χ g : ℂ) * (χ g : ℂ) = ((ν ^ (1 - (m : ℤ))) g : ℂ)) :
    ConjugatePairEquiv (block ν (σ.twist χ) m) (block ν (σ.twist χ) m).dual := by
  let e := (unitary_riesz σ hu).choose
  have he := (unitary_riesz σ hu).choose_spec
  let ρ := σ.twist χ
  let τ := ρ.dual.twist (ν ^ (1 - (m : ℤ)))
  have ha : ∀ g x, e (ρ.representation g x) = τ.representation g (e x) := by
    intro g x
    apply LinearMap.ext
    intro y
    change e ((χ g : ℂ) • σ.representation g x) y =
      ((ν ^ (1 - (m : ℤ))) g : ℂ) * e x ((χ g⁻¹ : ℂ) • σ.representation g⁻¹ y)
    rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, show e (σ.representation g x) y = _
      from he g x y, map_smul, smul_eq_mul, ← hχ, ← mul_assoc, mul_assoc _ (χ g : ℂ),
      ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, mul_one]
  exact (onBlock (σ := ρ) (τ := τ) hν e ha m).trans (Blocks.blockDualEquiv ν ρ m).symm

end ConjugatePairEquiv

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- The centered block in the common-closure normalization. -/
def centeredBlock (σ : FiniteRepresentation.{0,u,max u v} ℂ (weilSubgroup F E)) (m : ℕ) :
    Pair.{u,v} F E :=
  block (normCharacter F E).toMonoidHom
    (σ.twist (character F E ((1 - (m : ℂ)) / 2)).toMonoidHom) m

theorem centering_square (F : PadicField.{u} p) (E : Extension F) (m : ℕ) (g : weilSubgroup F E) :
    let χ := (character F E ((1 - (m : ℂ)) / 2)).toMonoidHom
    conj (χ g : ℂ) * (χ g : ℂ) =
      (((normCharacter F E).toMonoidHom ^ (1 - (m : ℤ))) g : ℂ) := by
  let q := baseCardinality F
  let d := (baseDegree F E g).toAdd
  have hq : Complex.exp (Real.log q : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (baseCardinality_pos F)]
  dsimp only
  rw [MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val]
  change conj (character F E _ g : ℂ) * (character F E _ g : ℂ) =
    (normCharacter F E g : ℂ) ^ (1 - (m : ℤ))
  rw [character_apply, normCharacter_apply]
  change conj (Complex.exp (-((1 - (m : ℂ)) / 2) * (Real.log q : ℂ)) ^ d) *
    Complex.exp (-((1 - (m : ℂ)) / 2) * (Real.log q : ℂ)) ^ d =
    ((q : ℂ) ^ (-d)) ^ (1 - (m : ℤ))
  rw [map_zpow₀, ← Complex.exp_conj, ← hq, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
    ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, map_neg, map_div₀, map_sub, map_one, map_ofNat, map_natCast,
    Complex.conj_ofReal]
  ring

def centeredBlock.conjugateDual (σ : FiniteRepresentation.{0,u,max u v} ℂ (weilSubgroup F E))
    (hu : σ.IsUnitary) (m : ℕ) :
    ConjugatePairEquiv (centeredBlock.{u,v} σ m) (centeredBlock.{u,v} σ m).dual := by
  refine ConjugatePairEquiv.centered σ hu m _ (fun g => ?_) (centering_square F E m)
  change conj (normCharacter F E g : ℂ) = (normCharacter F E g : ℂ)
  rw [normCharacter_apply, map_zpow₀, map_natCast]

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
