import Langlands.Endoscopy.Weighted.ToralMonodromyDegree
import Langlands.Endoscopy.Weighted.AuxiliaryWeyl
import Langlands.Endoscopy.Weighted.RootInduction
import Langlands.LinearAlgebra.RootPairingInvariantCharacter
import Langlands.LinearAlgebra.SimpleReflectionWords

/-! # Integral Levi weights and ellipticity -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection Multiplicative Langlands.LinearAlgebra.WeylCharacter

variable {D : BasedDatum} {G H : Type*} [Group G] [Group H]

namespace ToralMonodromy
variable (m : G →* D.datum.Aut) (S : Set D.I)

/-- The lattice of invariant weights vanishing on the specified coroots. -/
def leviWeights : Submodule ℤ D.X where
  carrier := {x | x ∈ fixedWeights m ∧ ∀ i ∈ S, D.datum.toLinearMap x (D.datum.coroot i) = 0}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, fun i hi => by
    rw [map_add, LinearMap.add_apply, hx.2 i hi, hy.2 i hi, zero_add]⟩
  smul_mem' a _ hx := ⟨Submodule.smul_mem _ a hx.1, fun i hi => by
    rw [map_smul, LinearMap.smul_apply, hx.2 i hi, smul_zero]⟩

private def expInt : Multiplicative ℤ →* ℂˣ where
  toFun z := Units.mk0 (Real.exp z.toAdd : ℂ) (by exact_mod_cast Real.exp_ne_zero _)
  map_one' := by apply Units.ext; simp
  map_mul' x y := by apply Units.ext; simp [Real.exp_add]

private theorem expInt_injective : Function.Injective expInt := by
  intro x y h
  have he : (Real.exp (x.toAdd : ℝ) : ℂ) = Real.exp (y.toAdd : ℝ) := congrArg Units.val h
  apply Multiplicative.toAdd.injective
  exact_mod_cast Real.exp_injective (Complex.ofReal_injective he)

/-- The point obtained by evaluating a weight at the real exponential of one. -/
def expWeight (x : D.X) : DualTorus D :=
  expInt.comp (D.datum.toLinearMap x).toAddMonoidHom.toMultiplicative

private theorem expWeight_pow_eq (x : D.X) {n : ℕ} (hn : n ≠ 0) (y z : D.Y) :
    (expWeight x ^ n) (ofAdd y) = (expWeight x ^ n) (ofAdd z) ↔
      D.datum.toLinearMap x y = D.datum.toLinearMap x z := by
  rw [MonoidHom.pow_apply, MonoidHom.pow_apply]
  change expInt (ofAdd (D.datum.toLinearMap x y)) ^ n =
    expInt (ofAdd (D.datum.toLinearMap x z)) ^ n ↔ _
  rw [← map_pow expInt, ← map_pow expInt, expInt_injective.eq_iff, ← ofAdd_nsmul, ← ofAdd_nsmul,
    ofAdd.injective.eq_iff, nsmul_right_inj hn]

/-- A nonzero power detects the same integral fixed weights. -/
theorem expWeight_pow_mem_iff (x : D.X) {n : ℕ} (hn : n ≠ 0) :
    expWeight x ^ n ∈ (originalSystem D m).center S ↔ x ∈ leviWeights m S := by
  have hf (g : G) : dualAction D (m g) (expWeight x ^ n) = expWeight x ^ n ↔
      (m g).weightEquiv x = x := by
    have ht (y : D.Y) : D.datum.toLinearMap ((m g).weightEquiv x) y =
        D.datum.toLinearMap x ((m g).coweightEquiv y) :=
      LinearMap.congr_fun ((m g).toHom.weight_coweight_transpose_apply _ _ y) x
    constructor
    · intro h
      apply D.datum.toPerfPair.injective
      apply LinearMap.ext
      intro y
      exact (ht y).trans ((expWeight_pow_eq x hn _ _).mp (DFunLike.congr_fun h (ofAdd y)))
    · intro h
      apply MonoidHom.ext
      intro z
      apply (expWeight_pow_eq x hn ((m g).coweightEquiv z.toAdd) z.toAdd).mpr
      rw [← ht, h]
  have hc (i : D.I) : (expWeight x ^ n) (ofAdd (D.datum.coroot i)) = 1 ↔
      D.datum.toLinearMap x (D.datum.coroot i) = 0 := by
    simpa only [ofAdd_zero, map_one, map_zero] using expWeight_pow_eq x hn (D.datum.coroot i) 0
  exact ⟨fun h => ⟨fun g => (hf g).mp (h.1 g), fun i hi => (hc i).mp (h.2 i hi)⟩,
    fun h => ⟨fun g => (hf g).mpr (h.1 g), fun i hi => (hc i).mpr (h.2 i hi)⟩⟩

theorem expWeight_mem_iff (x : D.X) :
    expWeight x ∈ (originalSystem D m).center S ↔ x ∈ leviWeights m S := by
  rw [← pow_one (expWeight x)]
  exact expWeight_pow_mem_iff m S x one_ne_zero

variable {m S} {p : H →* D.datum.Aut} {T : Set D.I}

private theorem centerIndex_pow_mem {A : Type*} [CommGroup A] (Z : Subgroup A)
    {K : Subgroup A} {a : A} (ha : a ∈ K) : a ^ centerIndex Z K ∈ Z :=
  Z.pow_relIndex_mem ha

theorem leviWeights_eq_of_center_eq
    (h : (originalSystem D m).center S = (originalSystem D p).center T) :
    leviWeights m S = leviWeights p T := by
  ext x
  rw [← expWeight_mem_iff, h, expWeight_mem_iff]

theorem leviWeights_eq_of_finite_index
    (hle : (originalSystem D m).center S ≤ (originalSystem D p).center T)
    (hi : centerIndex ((originalSystem D m).center S) ((originalSystem D p).center T) ≠ 0) :
    leviWeights m S = leviWeights p T := by
  ext x
  constructor
  · exact fun h => (expWeight_mem_iff p T x).mp (hle ((expWeight_mem_iff m S x).mpr h))
  · intro h
    apply (expWeight_pow_mem_iff m S x hi).mp
    exact centerIndex_pow_mem _ ((expWeight_mem_iff p T x).mpr h)

/-- An elliptic element forces every fixed weight to kill the Levi coroots. -/
theorem fixedWeights_eq_of_elliptic (h : ∃ g, IsLeviElliptic S (m g).weightEquiv) :
    fixedWeights m = leviWeights m S := by
  classical
  let _ := Fintype.ofFinite D.I
  obtain ⟨g, hg⟩ := h
  refine le_antisymm (fun x hx => ⟨hx, fun i hi => ?_⟩) (fun _ hx => hx.1)
  have hf (y : D.X) : D.datum.RootForm x ((m g).weightEquiv y) = D.datum.RootForm x y := by
    have he : D.datum.RootForm ((m g).weightEquiv x) ((m g).weightEquiv y) = D.datum.RootForm x y :=
      D.datum.rootForm_weightMap_weightMap (m g) x y
    rwa [hx g] at he
  have he := rootForm_root_mul_pairing (P := D.datum) i x
  have hsym : D.datum.RootForm (D.datum.root i) x = D.datum.RootForm x (D.datum.root i) :=
    D.datum.rootForm_symmetric.eq (D.datum.root i) x
  rw [hsym, hg _ hf i hi, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (rootForm_root_self_pos (P := D.datum) i).ne'

end ToralMonodromy

open ToralMonodromy

theorem RootInduction.leviWeights_eq {ρ σ : G →* D.datum.Aut} {S M : Set D.I}
    (R : RootInduction ρ σ S M) : leviWeights σ M = leviWeights ρ S :=
  leviWeights_eq_of_finite_index R.center_le R.elliptic

end Langlands.Endoscopy.Weighted
