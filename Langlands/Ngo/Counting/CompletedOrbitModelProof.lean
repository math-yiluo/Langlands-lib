import Langlands.Ngo.Counting.CompletedOrbitModel
import Langlands.Ngo.Counting.CompletedLangProof
import Langlands.Galois.Local.SeparableUnramifiedCompletedValuationProof
import Langlands.GroupScheme.IntegralModel.IntegralPointAutomorphisms

/-! # The completed action on integral and stabilizer coordinates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open GaloisCocycle ActionStabilizer Endoscopy.StableOrbit Endoscopy.TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open MulAction ValuativeRel TwistedCoset _root_.Topology BaseChange.Unitary

universe u

namespace CompletedOrbitModel

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  {G : GroupScheme (Spec (.of F))}

private theorem extend (h : rationalPoints G) :
    baseChangeCoeffEquiv F K G (rationalExtend F K G h) = sectionProjection K F ≫ h := by
  rw [baseChangeCoeffEquiv_rationalExtend]
  apply Over.OverMorphism.ext
  change baseMap F K ≫ (rationalCoeffEquiv F G h).left = baseMap F K ≫ h.left
  rw [rationalCoeffEquiv_left]

private theorem cancel {p q : rationalPoints G}
    (h : sectionProjection K F ≫ p = sectionProjection K F ≫ q) : p = q := by
  have : Epi (sectionProjection K F) := by
    have := FieldPoints.effectiveEpi_specMap F K
    have : Epi (sectionProjection K F).left := inferInstanceAs
      (Epi (Spec.map (CommRingCat.ofHom (algebraMap F K))))
    exact Over.epi_of_epi_left _
  exact (cancel_epi (sectionProjection K F)).mp h

private theorem stabilizer {Z : Over (Spec (.of F))} [IsSeparated Z.hom]
    (b : SchemeAction G Z) (x : Over.mk (𝟙 (Spec (.of F))) ⟶ Z)
    {J : GroupScheme (Spec (.of F))} (t : J ≅ fibreGroup b x) (a : rationalPoints J) :
    (coefficientStabilizerEquiv K b x t (baseChangeCoeffEquiv F K J (rationalExtend F K J a))).val =
      sectionProjection K F ≫ baseChangeBasePointsEquiv (𝟙 _) G
        (rationalPoints.map (t.hom ≫ fibreInclusion b x) a) := by
  rw [coefficientStabilizerEquiv_val, extend]
  apply Over.OverMorphism.ext
  rw [Over.comp_left, baseChangeIdIso_hom_left, Over.comp_left, Over.comp_left,
    Over.comp_left, baseChangeBasePointsEquiv_left, rationalPoints.map_apply, Over.comp_left]
  simp only [Category.assoc]
  exact Category.assoc _ _ _

private theorem stable [ValuativeRel F] (N : IntegralModel ↥𝒪[F] F G)
    (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]
    (τ : Gal(L/F)) (hτ : ∀ z : L,
      τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
    (a : rationalPoints (baseChanged F L G)) (ha : a ∈ (N.baseChangeValued L).integralPoints) :
    rationalConjugate F L G τ a ∈ (N.baseChangeValued L).integralPoints := by
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) := by
    constructor
    intro x y
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      ValuativeRel.valuation L (algebraMap F L x) ≤ ValuativeRel.valuation L (algebraMap F L y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
  exact (N.mem_baseChange_integralPoints_rationalConjugate_iff ↥𝒪[L] L τ hτ a).mpr ha

end CompletedOrbitModel

set_option maxHeartbeats 2100000 in
/-- Integral Lang solutions and the rational stabilizer comparison survive
passage to the coefficient coordinates of the completed action. -/
theorem completedOrbitModel : CompletedOrbitModelStatement.{u} := by
  intro F _ _ _ _ Fr hFr L τ
  have hτ := completedFieldAut_integer F (Fr.restrictNormal (inertiaFixedField F))
  refine ⟨hτ, ?_⟩
  intro K _ _ _ _ i G _ N _ _ B
  let : TopologicalSpace B := G.affinePointsTopologicalSpace _
  intro H σ U E hE
  let e := baseChangeCoeffEquiv F L G
  let r := rationalConjugate F L G τ
  have comm (a) : e (r a) = σ (e a) := baseChangeCoeffEquiv_rationalConjugate F L G τ a
  have he (p : fixedGroup Gal(K/F) B) (a : rationalPoints G)
      (ha : p.val = sectionProjection K F ≫ a) : (E p).val = sectionProjection L F ≫ a := by
    obtain ⟨b, hb, h⟩ := hE p
    rwa [CompletedOrbitModel.cancel K (hb.symm.trans ha)] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨r a, ?_, comm a⟩
    exact CompletedOrbitModel.stable N L τ hτ a ha
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨d, hd, eq⟩ := (completedLang F Fr hFr).2 N 1 Nat.one_pos a ha
    refine ⟨e d, ⟨d, hd, rfl⟩, ?_⟩
    change e a * σ (e d) = e d
    rw [← comm, ← map_mul]
    exact congrArg e eq
  · intro p
    obtain ⟨a, hp, hep⟩ := hE p
    have hp' : p = GaloisPoint.rationalFixedHomeomorph F K G i a := by
      apply Subtype.ext
      rw [hp, ← CompletedOrbitModel.extend, baseChangeCoeffEquiv_rationalExtend]
      rfl
    change (E p).val ∈ U ↔ p ∈ N.fixedIntegral K i
    rw [hep, ← CompletedOrbitModel.extend, hp']
    exact (Subgroup.mem_map_iff_mem e.injective).trans
      ((N.mem_integralPoints_rationalExtend_iff_valued L a).trans (N.mem_fixedIntegral K i a).symm)
  intro Z _ b x y hy T _ t M _ _
  let := actionOnSections L b
  intro s
  subst y
  let c := (baseChangeCoeffEquiv F L T.toGrp).trans (coefficientStabilizerEquiv L b x t)
  refine ⟨(completedLang F Fr hFr).2 M 1 Nat.one_pos, c, fun _ => rfl, ?_, ?_⟩
  · intro a
    change (coefficientStabilizerEquiv L b x t
      (baseChangeCoeffEquiv F L T.toGrp (rationalConjugate F L T.toGrp τ a))).val = _
    rw [baseChangeCoeffEquiv_rationalConjugate]
    exact coefficientStabilizerEquiv_conjugate L b x t τ _
  · intro a
    exact (CompletedOrbitModel.stabilizer L b x t a).trans
      (he _ _ (fixedStabilizerHomeomorph_val K b x i t a)).symm

end Langlands.Ngo.Counting
