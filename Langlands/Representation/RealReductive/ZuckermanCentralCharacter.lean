import Langlands.Representation.RealReductive.ZuckermanCohomology
import Langlands.Representation.RealReductive.CompactCartanLowestVerma
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof

/-! # Central characters on Zuckerman cohomology -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair
open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Induced

variable {L M I : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M] [Module ℂ M]
  [LieRing I] [LieAlgebra ℂ I] {π : L →ₗ⁅ℂ⁆ Module.End ℂ M} (s : LieSubalgebra ℂ L) (q : ℕ)
  {d : I →ₗ⁅ℂ⁆ Module.End ℂ M} (hd : ∀ Y X m, π Y (d X m) = d X (π Y m))

/-- The enveloping action induced by a commuting Lie action can be computed
on representatives by acting on the values of a cocycle. -/
theorem inducedLie_lift_mkQ (a : UniversalEnvelopingAlgebra ℂ I) (z : relativeCocycles π s q) :
    ∃ w : relativeCocycles π s q,
      lift ℂ (inducedLie q s d hd) a ((relativeCoboundaries π s q).mkQ z) =
        (relativeCoboundaries π s q).mkQ w ∧ ∀ x, w.val x = lift ℂ d a (z.val x) := by
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom ℂ I t = a := RingCon.mkₐ_surjective (α := ℂ) _ a
  induction t using TensorAlgebra.induction generalizing z with
  | algebraMap c =>
    refine ⟨c • z, ?_, fun x => ?_⟩
    · rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
    · rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
      rfl
  | «ι» X =>
    change ∃ w : relativeCocycles π s q,
      lift ℂ (inducedLie q s d hd) (ι ℂ X) ((relativeCoboundaries π s q).mkQ z) =
        (relativeCoboundaries π s q).mkQ w ∧ ∀ x, w.val x = lift ℂ d (ι ℂ X) (z.val x)
    rw [lift_ι_apply, lift_ι_apply]
    exact ⟨onCocycles s q (d X) (fun Y => hd Y X) z, rfl, fun _ => rfl⟩
  | add a b ha hb =>
    obtain ⟨v, hv, hva⟩ := ha z
    obtain ⟨w, hw, hwb⟩ := hb z
    refine ⟨v + w, ?_, fun x => ?_⟩
    · rw [map_add, map_add, LinearMap.add_apply, hv, hw, map_add]
    · rw [map_add, map_add, LinearMap.add_apply, ← hva, ← hwb]
      rfl
  | mul a b ha hb =>
    obtain ⟨v, hv, hvb⟩ := hb z
    obtain ⟨w, hw, hwa⟩ := ha v
    refine ⟨w, ?_, fun x => ?_⟩
    · rw [map_mul, map_mul, Module.End.mul_apply, hv, hw]
    · rw [hwa, hvb, map_mul, map_mul, Module.End.mul_apply]

/-- Scalar actions of enveloping algebra elements descend to relative cohomology. -/
theorem inducedLie_lift_scalar {a : UniversalEnvelopingAlgebra ℂ I} {c : ℂ}
    (ha : lift ℂ d a = c • 1) : lift ℂ (inducedLie q s d hd) a = c • 1 := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
  obtain ⟨w, hw, hw'⟩ := inducedLie_lift_mkQ s q hd a z
  have he : w = c • z := cocycles_ext s q fun y => by
    rw [hw', ha, LinearMap.smul_apply, Module.End.one_apply]
    rfl
  rw [hw, he, map_smul, LinearMap.smul_apply, Module.End.one_apply]

end Induced

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  (ρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- Evaluation turns the twisted enveloping action into the original action
precomposed with the adjoint automorphism. -/
theorem twisted_lift_apply (a : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)
    (f : functions R V) (k : R.maximalCompact) :
    (lift ℂ (twisted ρ) a f).val k = lift ℂ ρ (R.envelopingAdjoint (k : G) a) (f.val k) := by
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom ℂ R.complexLieAlgebra t = a :=
    RingCon.mkₐ_surjective (α := ℂ) _ a
  induction t using TensorAlgebra.induction generalizing f with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    rfl
  | «ι» X =>
    change (lift ℂ (twisted ρ) (ι ℂ X) f).val k =
      lift ℂ ρ (R.envelopingAdjoint (k : G) (ι ℂ X)) (f.val k)
    rw [lift_ι_apply, R.envelopingAdjoint_ι, lift_ι_apply]
    rfl
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, ha, hb]
  | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, ha, hb]

variable (t : LieSubalgebra ℂ R.kAlgebra) (q : ℕ)

/-- For an inner-type group, Zuckerman cohomology preserves the scalar
by which each central element acts. -/
theorem lieAction_central (hI : R.IsInnerType) (z : R.envelopingCenter) {c : ℂ}
    (hz : lift ℂ ρ z.val = c • 1) : lift ℂ (lieAction ρ t q) z.val = c • 1 := by
  apply inducedLie_lift_scalar t q (diagonal_twisted ρ)
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext k
  rw [twisted_lift_apply, innerTypeEnvelopingCenter A G R hI (k : G) z.val z.property,
    hz, LinearMap.smul_apply, Module.End.one_apply]
  rfl

variable (R) {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

/-- Zuckerman cohomology with coefficients in the opposite-chamber Verma module. -/
abbrev lowestVermaModule (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (X₀ : 𝔱) (lam : 𝔱 →ₗ[ℝ] ℂ)
    (s : LieSubalgebra ℂ R.kAlgebra) (n : ℕ) : ModuleRep R.harishChandraPair :=
  pairModule (R.compactCartanLowestVermaAction Δ X₀ lam) s n

/-- The cohomology of the lowest Verma module has scalar central action
at the original parameter, in every degree. -/
theorem lowestVermaModule_central (hI : R.IsInnerType) (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀)
    (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀) (lam : 𝔱 →ₗ[ℝ] ℂ) (z : R.envelopingCenter) :
    lift ℂ (lowestVermaModule R Δ X₀ lam t q).lieAction z.val =
      R.compactCartanCentralCharacter h𝔱 hΔ lam z • 1 :=
  lieAction_central _ t q hI z (R.compactCartanLowestVermaAction_central h𝔱 hΔ hX₀ hΔX₀ lam z)

end Langlands.RealReductive.Zuckerman
