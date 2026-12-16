import Langlands.Endoscopy.LocalDuality.Components
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Restriction to torsion computes the components of the fixed dual -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open Representation Multiplicative

universe u v

/-- The quotient by torsion is free, so the inclusion of torsion has a retraction. -/
private theorem torsion_retraction (A : Type v) [AddCommGroup A] [Module.Finite ℤ A] :
    ∃ r : A →ₗ[ℤ] Submodule.torsion ℤ A, ∀ t : Submodule.torsion ℤ A, r t = t := by
  let T := Submodule.torsion ℤ A
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  let r : A →ₗ[ℤ] A := LinearMap.id - s.comp T.mkQ
  have h : ∀ x, r x ∈ T := by
    intro x
    apply (Submodule.Quotient.mk_eq_zero T).mp
    change T.mkQ (x - s (T.mkQ x)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
  refine ⟨LinearMap.codRestrict T r h, fun t => Subtype.ext ?_⟩
  change t.val - s (T.mkQ t.val) = t.val
  rw [T.mkQ_apply, (Submodule.Quotient.mk_eq_zero T).mpr t.property, map_zero, sub_zero]

/-- A character trivial on torsion admits an additive logarithm, by projectivity
of the quotient by torsion. -/
private theorem exists_additive_log {A : Type v} [AddCommGroup A] [Module.Finite ℤ A]
    (χ : Multiplicative A →* ℂˣ) (hχ : ∀ t : Submodule.torsion ℤ A, χ (ofAdd t.val) = 1) :
    ∃ l : A →ₗ[ℤ] ℂ, ∀ x, Complex.exp (l x) = (χ (ofAdd x) : ℂ) := by
  let T := Submodule.torsion ℤ A
  let f := (MonoidHom.toAdditiveRight χ).toIntLinearMap
  have hf : T ≤ LinearMap.ker f := fun x hx => congrArg Additive.ofMul (hχ ⟨x, hx⟩)
  let E := (MonoidHom.toAdditiveRight Complex.expMonoidHom.toHomUnits).toIntLinearMap
  have hE : Function.Surjective E := by
    intro z
    exact ⟨Complex.log z.toMul.val, congrArg Additive.ofMul
      (Units.ext (Complex.exp_log z.toMul.ne_zero))⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property E (T.liftQ f hf) hE
  refine ⟨g.comp T.mkQ, fun x => ?_⟩
  exact congrArg (fun z : Additive ℂˣ => z.toMul.val) (LinearMap.congr_fun hg (T.mkQ x))

variable {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M] (ρ : Representation ℤ Γ M)

/-- Pull a character back along the coinvariant projection. -/
private def pullCharacter (χ : Multiplicative (Coinvariants ρ) →* ℂˣ) : fixedDual ρ :=
  ⟨χ.comp (Coinvariants.mk ρ).toAddMonoidHom.toMultiplicative, fun σ x =>
    congrArg (fun y => χ (ofAdd y)) (Coinvariants.mk_self_apply ρ σ x)⟩

private theorem onCoinvariants_pull (χ : Multiplicative (Coinvariants ρ) →* ℂˣ) :
    onCoinvariants ρ (pullCharacter ρ χ) = χ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨y, hy⟩ := Coinvariants.mk_surjective ρ x.toAdd
  change onCoinvariants ρ (pullCharacter ρ χ) (ofAdd x.toAdd) = χ (ofAdd x.toAdd)
  rw [← hy]
  rfl

/-- Each torsion coordinate is a continuous evaluation with finite image. -/
private theorem connectedComponent_le_ker [Finite (TorsionCoinvariants ρ)] :
    Subgroup.connectedComponentOfOne (fixedDual ρ) ≤ (torsionRestriction ρ).ker := by
  intro κ hκ
  apply MonoidHom.mem_ker.mpr
  apply MonoidHom.ext
  intro t
  let f : fixedDual ρ → ℂˣ := fun η => torsionRestriction ρ η t
  have hf : Continuous f := by
    obtain ⟨y, hy⟩ := Coinvariants.mk_surjective ρ t.toAdd.val
    change Continuous (fun η => onCoinvariants ρ η (ofAdd t.toAdd.val))
    rw [← hy]
    exact (continuous_apply y).comp (show Continuous (coordinates ρ) from continuous_induced_dom)
  have hfin : (f '' connectedComponent 1).Finite := by
    refine (Set.finite_range (fun χ : Multiplicative (TorsionCoinvariants ρ) →* ℂˣ => χ t)).subset ?_
    rintro _ ⟨η, _, rfl⟩
    exact ⟨torsionRestriction ρ η, rfl⟩
  have hconn : IsPreconnected (f '' connectedComponent 1) :=
    isPreconnected_connectedComponent.image f hf.continuousOn
  have hsub := hconn.isDiscrete_iff_subsingleton.mp hfin.isDiscrete
  exact hsub ⟨κ, hκ, rfl⟩ ⟨1, mem_connectedComponent,
    DFunLike.congr_fun (map_one (torsionRestriction ρ)) t⟩

variable [Module.Finite ℤ M]

/-- Every character on the torsion of the coinvariants extends to a fixed character. -/
theorem torsionRestriction_surjective : Function.Surjective (torsionRestriction ρ) := by
  intro χ
  have : Module.Finite ℤ (Coinvariants ρ) := Coinvariants.instFinite ρ
  obtain ⟨r, hr⟩ := torsion_retraction (Coinvariants ρ)
  let ψ := χ.comp r.toAddMonoidHom.toMultiplicative
  refine ⟨pullCharacter ρ ψ, MonoidHom.ext fun x => ?_⟩
  change onCoinvariants ρ (pullCharacter ρ ψ) (ofAdd x.toAdd.val) = χ x
  rw [onCoinvariants_pull]
  exact congrArg (fun y => χ (ofAdd y)) (hr x.toAdd)

/-- Exponentiating scalar multiples of a logarithm gives a connected family of fixed points. -/
private theorem ker_le_connectedComponent :
    (torsionRestriction ρ).ker ≤ Subgroup.connectedComponentOfOne (fixedDual ρ) := by
  intro κ hκ
  have : Module.Finite ℤ (Coinvariants ρ) := Coinvariants.instFinite ρ
  have hχ : ∀ t : TorsionCoinvariants ρ, onCoinvariants ρ κ (ofAdd t.val) = 1 :=
    fun t => DFunLike.congr_fun (MonoidHom.mem_ker.mp hκ) (ofAdd t)
  obtain ⟨l, hl⟩ := exists_additive_log (onCoinvariants ρ κ) hχ
  let F : ℂ → fixedDual ρ := fun z => pullCharacter ρ
    (Complex.expMonoidHom.toHomUnits.comp (z • l).toAddMonoidHom.toMultiplicative)
  have hF : Continuous F := by
    apply (continuous_induced_rng (f := coordinates ρ)).mpr
    refine continuous_pi fun x => Units.isEmbedding_val₀.continuous_iff.mpr ?_
    change Continuous (fun z : ℂ => Complex.exp (z * l (Coinvariants.mk ρ x)))
    exact Complex.continuous_exp.comp (continuous_id.mul continuous_const)
  have h0 : F 0 = 1 := by
    refine Subtype.ext (MonoidHom.ext fun x => Units.ext ?_)
    change Complex.exp (0 * l (Coinvariants.mk ρ x.toAdd)) = 1
    rw [zero_mul, Complex.exp_zero]
  have h1 : F 1 = κ := by
    refine Subtype.ext (MonoidHom.ext fun x => Units.ext ?_)
    change Complex.exp (1 * l (Coinvariants.mk ρ x.toAdd)) = (κ.val x : ℂ)
    rw [one_mul, hl]
    rfl
  have : PreconnectedSpace ℂ := ⟨(convex_univ (𝕜 := ℝ)).isPreconnected⟩
  exact (isPreconnected_range hF).subset_connectedComponent ⟨0, h0⟩ ⟨1, h1⟩

/-- Restricting fixed characters to the torsion in the coinvariants induces the
component group isomorphism. -/
theorem componentDuality : ComponentDualityStatement.{u, v} := by
  intro Γ _ M _ _ ρ
  have : Module.Finite ℤ (Coinvariants ρ) := Coinvariants.instFinite ρ
  have : Finite (TorsionCoinvariants ρ) :=
    Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  have hker := le_antisymm (connectedComponent_le_ker ρ) (ker_le_connectedComponent ρ)
  let e := (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (torsionRestriction_surjective ρ))
  exact ⟨inferInstance, Finite.of_injective e e.injective, e, fun _ => rfl⟩

end Langlands.Endoscopy.LocalDuality
