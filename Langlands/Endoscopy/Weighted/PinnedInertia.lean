import Langlands.Endoscopy.Weighted.LiePinnedUnramified
import Langlands.Endoscopy.Weighted.PinnedLieTarget

/-! # The inertial test at an embedded finite Galois stage -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme StarActionFiniteStage
open LocalGalois LocalGalois.Separable IntegralModel.UnramifiedTorusSplitting
open scoped _root_.CategoryTheory.MonObj ValuativeRel

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace LiePinnedModel

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
  [Algebra L (SeparableClosure F)] [IsScalarTower F L (SeparableClosure F)]
  (O : LocalField.TopologicalData F L)

/-- Restriction to an embedded Galois extension, with the valuation supplied
    by its own local realization. -/
theorem embedded_inertia (σ : Gal(L/F)) :
    σ ∈ Ramification.Local.inertia O F ↔ ∃ τ ∈ separableInertia F, τ.restrictNormal L = σ := by
  let j := IsScalarTower.toAlgHom F L (SeparableClosure F)
  let τ := σ.liftNormal (SeparableClosure F)
  have ht : ∀ x : L, τ (j x) = j (σ x) := by
    intro x
    change τ (algebraMap L (SeparableClosure F) x) = algebraMap L (SeparableClosure F) (σ x)
    rw [← AlgEquiv.restrictNormal_commutes τ, σ.restrict_liftNormal (SeparableClosure F)]
  rw [inertia_eq, RootCharacter.inertia_iff_lift j σ τ ht]
  refine exists_congr fun υ => and_congr_right fun _ => ?_
  constructor
  · intro h
    exact AlgEquiv.ext fun x => j.injective ((υ.restrictNormal_commutes L x).trans (h x))
  · rintro rfl x
    exact (υ.restrictNormal_commutes L x).symm

variable {N : DiagramPinned F (SeparableClosure F)} {H : LocalFieldIntegralModel F N.group}
  (P : LiePinnedModel N H)

attribute [local instance] unramifiedTorusSplittingNormedField unramifiedTorusSplittingUltrametric
  unramifiedTorusSplittingComplete unramifiedTorusSplittingHasExtension
  unramifiedTorusSplittingIntegerAlgebra

/-- A finite unramified field of definition for split integral coordinates. -/
structure SplitStage where
  field : FiniteGaloisIntermediateField F (SeparableClosure F)
  unramified : field.toIntermediateField ≤ inertiaFixedField F
  split : IsSplitTorus ((GroupScheme.baseChange
    (Spec.algebraMap ↥𝒪[F] (extensionIntegers F field.toIntermediateField))).obj P.torus.toGrp)

theorem exists_stage : Nonempty P.SplitStage := by
  obtain ⟨E, hE, hg, hu, _, hs⟩ := exists_finiteUnramified_isSplitTorus F P.torus P.relative
  exact ⟨⟨{ toIntermediateField := E, finiteDimensional := hE, isGalois := hg }, hu, hs⟩⟩

namespace SplitStage
variable {P} (B : P.SplitStage)
  (h : B.field.toIntermediateField ≤ (IsScalarTower.toAlgHom F L (SeparableClosure F)).fieldRange)

include h in
private theorem embedding : ∃ e : B.field.toIntermediateField →ₐ[F] L,
    ∀ x, e x ∈ IntermediateField.fixedField (Ramification.Local.inertia O F) := by
  let j := IsScalarTower.toAlgHom F L (SeparableClosure F)
  let e := j.equivFieldRange.symm.toAlgHom.comp (IntermediateField.inclusion h)
  have he (x : B.field.toIntermediateField) : j (e x) = x.val :=
    congrArg Subtype.val (j.equivFieldRange.apply_symm_apply (IntermediateField.inclusion h x))
  refine ⟨e, fun x σ => ?_⟩
  obtain ⟨τ, hτ, ht⟩ := (embedded_inertia O σ.val).mp σ.property
  change σ.val (e x) = e x
  rw [← ht]
  apply j.injective
  refine (τ.restrictNormal_commutes L (e x)).trans ?_
  change τ (j (e x)) = j (e x)
  rw [he]
  exact (mem_inertiaFixedField_iff F _).mp (B.unramified x.property) τ hτ

include h in
theorem splits_embedded : P.Splits O := by
  let := O.valuativeRel
  let := O.valuativeExtension
  let D := IntermediateField.fixedField (Ramification.Local.inertia O F)
  let v := (ValuativeRel.valuation L).comap (algebraMap D L)
  have : (ValuativeRel.valuation F).HasExtension v := by
    constructor
    intro x y
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      ValuativeRel.valuation L (algebraMap F L x) ≤ ValuativeRel.valuation L (algebraMap F L y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
  let E := B.field.toIntermediateField
  obtain ⟨e, he⟩ := embedding O B h
  let d : E →ₐ[F] D := e.codRestrict D.toSubalgebra he
  let ψ := d.toRingHom.comp (extensionIntegers F E).subtype
  have hi (x : extensionIntegers F E) : ψ x ∈ v.integer := by
    change ValuativeRel.valuation L (e x) ≤ 1
    apply GaloisCohomology.Local.valuation_le_one_of_spectralNorm_le_one (K := F)
    change spectralNorm F L (e x) ≤ 1
    rw [spectralNorm, minpoly.algHom_eq e e.injective, ← spectralNorm]
    exact x.property
  let φ := ψ.codRestrict v.integer hi
  let c := Spec.map (CommRingCat.ofHom φ)
  have hc : c ≫ Spec.algebraMap ↥𝒪[F] (extensionIntegers F E) = Spec.algebraMap ↥𝒪[F] ↥v.integer := by
    dsimp only [c, Spec.algebraMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun f : ↥𝒪[F] →+* ↥v.integer => Spec.map (CommRingCat.ofHom f))
    exact RingHom.ext fun x => Subtype.ext (d.commutes x.val)
  exact IsSplitTorus.of_iso (groupTowerIsoOf _ c _ hc P.torus.toGrp) (B.split.baseChange c)

def atStage : LiePinnedIntegral O N H :=
  Classical.choice (P.nonempty_integral O (splits_embedded O B h))

end SplitStage
end LiePinnedModel

namespace PinnedLieTarget

open GeometricLie RationalLie LocalDuality
open scoped GroupScheme.Lie.FieldLie

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (D : PinnedLieTarget M X T₀) (O : LocalField.TopologicalData F D.L)

/-- Test ramification directly on the barred pinning. The identification of
    automorphisms allows a different presentation of its based root datum. -/
theorem ramified_iff (H : DiagramPinned F (SeparableClosure F))
    (e : H.datum.datum.Aut ≃* D.H.datum.Aut)
    (hb : ∀ σ : Gal(SeparableClosure F/F), D.J.b (σ.restrictNormal D.L) = e (pinningStar H.pin σ).val) :
    D.J.barredInertia O ≠ 1 ↔ ∃ σ ∈ separableInertia F, (pinningStar H.pin σ).val ≠ 1 := by
  rw [D.J.barredInertia_ne_one_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨τ, hτ, ht⟩ := (LiePinnedModel.embedded_inertia O σ.val).mp σ.property
    refine ⟨τ, hτ, fun he => hσ ?_⟩
    rw [← ht, hb, he, map_one]
  · rintro ⟨τ, hτ, ht⟩
    refine ⟨⟨τ.restrictNormal D.L, (LiePinnedModel.embedded_inertia O _).mpr ⟨τ, hτ, rfl⟩⟩, ?_⟩
    change D.J.b (τ.restrictNormal D.L) ≠ 1
    rw [hb, ← map_one e]
    exact fun he => ht (e.injective he)

end PinnedLieTarget
end Langlands.Endoscopy.Weighted
