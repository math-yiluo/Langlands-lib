import Langlands.AlgebraicGeometry.Picard.SectionZeroIdealDual
import Langlands.AlgebraicGeometry.Picard.LineBundleSectionVanishingProof
import Langlands.AlgebraicGeometry.Picard.AmpleIsoProof
import Langlands.AlgebraicGeometry.Modules.PositiveSectionPowerGenerationLocusProof
import Langlands.AlgebraicGeometry.Modules.SectionPullbackBridge

/-! # Ampleness from symmetric translates of a Cartier complement -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.SchemeModule Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard

namespace SectionZeroIdeal

set_option maxHeartbeats 600000 in
private theorem mem_support_iff_on_field (k : Type u) [Field k]
    (L : LineBundle (Spec (CommRingCat.of k))) (s : L.sections) :
    IsLocalRing.closedPoint k ∈ (zeroIdeal L s).support ↔ s = 0 := by
  let X := Spec (CommRingCat.of k)
  let x := IsLocalRing.closedPoint k
  obtain ⟨U, hxU, t, ht⟩ := exists_affine_frame L x
  have hU : U.1 = ⊤ := top_unique fun z _ ↦ (Subsingleton.elim x z) ▸ hxU
  have hframe : ∃ t : Γ(L.obj, (⊤ : X.Opens)), Scheme.Modules.IsFrameOn t ⊤ := by
    rw [← hU]
    exact ⟨t, ht⟩
  obtain ⟨t₀, ht₀⟩ := hframe
  let r := frameEquiv ht₀ s
  have hs : s = r • t₀ := by
    apply (frameEquiv ht₀).injective
    rw [frameEquiv_smul]
  have hsr : s = 0 ↔ r = 0 := by
    change s = 0 ↔ frameEquiv ht₀ s = 0
    rw [map_eq_zero_iff _ (frameEquiv ht₀).injective]
  have hres : res L s (⊤ : X.Opens) = s := map_id_apply s
  have hI : (zeroIdeal L s).ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {r} :=
    zeroIdeal_ideal_of_frame L s ⟨⊤, isAffineOpen_top X⟩ ht₀ r (hres.trans hs)
  have hx : x = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
  rw [hsr, Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top X⟩) trivial,
    hI, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
  let e := Scheme.ΓSpecIso (CommRingCat.of k)
  let a : k := e.hom r
  change (x : Spec (CommRingCat.of k)) ∉ (Spec (CommRingCat.of k)).basicOpen r ↔ r = 0
  calc
    _ ↔ x ∉ PrimeSpectrum.basicOpen a := by
      rw [show r = e.inv a from (Iso.hom_inv_id_apply e r).symm, basicOpen_eq_of_affine]
    _ ↔ r = 0 := by
      rw [hx, PrimeSpectrum.mem_basicOpen, not_not]
      exact (map_eq_zero_iff _ e.commRingCatIsoToRingEquiv.injective)

/-- The support of the zero ideal of a section is the closed complement of its generation open. -/
theorem mem_support_iff_not_mem_trivializationOpen {X : Scheme.{u}} (L : LineBundle X)
    (s : L.sections) (x : X) :
    x ∈ (zeroIdeal L s).support ↔ x ∉ trivializationOpen L.obj s := by
  let k := X.residueField x
  let f := X.fromSpecResidueField x
  let y := IsLocalRing.closedPoint k
  have h : f y = x := Scheme.fromSpecResidueField_apply _ _
  calc
    x ∈ (zeroIdeal L s).support ↔ y ∈ ((zeroIdeal L s).comap f).support := by
      rw [Scheme.IdealSheafData.support_comap]
      change x ∈ (zeroIdeal L s).support ↔ f y ∈ (zeroIdeal L s).support
      rw [h]
    _ ↔ VanishesAlong L f s := by
      rw [zeroIdeal_comap f L s]
      have hpb : SectionZeroIdeal.pullbackSection f L s =
          Langlands.SchemeModule.pullbackSection f L.obj s := by
        rw [pullbackSection_eq_sectionPullback]
        exact map_id_apply (Langlands.Scheme.Modules.sectionPullback f L.obj ⊤ s)
      change _ ↔ Langlands.SchemeModule.pullbackSection f L.obj s = 0
      rw [← hpb]
      exact mem_support_iff_on_field k ((LineBundle.pullback f).obj L) _
    _ ↔ x ∉ trivializationOpen L.obj s := by
      have hv := vanishesAlong_field_iff L f s y
      change VanishesAlong L f s ↔ f y ∉ trivializationOpen L.obj s at hv
      rwa [h] at hv

end SectionZeroIdeal

/-- The canonical section of the divisor line bundle generates precisely off its support. -/
theorem EffectiveCartierDivisor.trivializationOpen_canonicalSection {X : Scheme.{u}}
    (D : EffectiveCartierDivisor X) {U : X.Opens}
    (hU : (D.ideal.support : Set X) = (U : Set X)ᶜ) :
    trivializationOpen D.lineBundle.obj D.canonicalSection = U := by
  ext x
  have h := SectionZeroIdeal.mem_support_iff_not_mem_trivializationOpen
    D.lineBundle D.canonicalSection x
  rw [SectionZeroIdeal.zeroIdeal_canonicalSection] at h
  change x ∈ (D.ideal.support : Set X) ↔ x ∉ trivializationOpen D.lineBundle.obj D.canonicalSection at h
  rw [hU] at h
  change x ∈ trivializationOpen D.lineBundle.obj D.canonicalSection ↔ x ∈ (U : Set X)
  simpa only [Set.mem_compl_iff, not_not] using not_congr h.symm

/-- Affine symmetric translates and isomorphisms of their section powers give ampleness. -/
def CartierComplementTranslationAmpleStatement : Prop :=
  ∀ {X : Scheme.{u}} [CompactSpace X] [X.IsSeparated] (D : EffectiveCartierDivisor X) {U : X.Opens},
    (D.ideal.support : Set X) = (U : Set X)ᶜ → IsAffineOpen U →
    (∀ x : X, ∃ (t : X ≅ X) (n : ℕ), 0 < n ∧
      x ∈ t.hom ⁻¹ᵁ U ∧ x ∈ t.inv ⁻¹ᵁ U ∧
      Nonempty (tensorObj (tensorPow ((LineBundle.pullback t.hom).obj D.lineBundle).obj n)
        (tensorPow ((LineBundle.pullback t.inv).obj D.lineBundle).obj n) ≅
          tensorPow D.lineBundle.obj (n + n))) →
    D.lineBundle.IsAmple

/-- Transport products of the two translated sections to sections of powers of the divisor bundle. -/
theorem EffectiveCartierDivisor.isAmple_of_symmetric_translates :
    CartierComplementTranslationAmpleStatement.{u} := by
  intro X _ _ D U hU haff htrans
  refine ⟨inferInstance, fun x ↦ ?_⟩
  obtain ⟨t, n, hn, ht, ht', ⟨e⟩⟩ := htrans x
  let L := (LineBundle.pullback t.hom).obj D.lineBundle
  let M := (LineBundle.pullback t.inv).obj D.lineBundle
  let s : L.sections := pullbackSection t.hom D.lineBundle.obj D.canonicalSection
  let r : M.sections := pullbackSection t.inv D.lineBundle.obj D.canonicalSection
  let tL : D.lineBundle.powSections (n + n) :=
    e.hom.app ⊤ (tensorSection _ _ (sectionPow L.obj s n) (sectionPow M.obj r n))
  have hL : trivializationOpen L.obj s = t.hom ⁻¹ᵁ U := by
    rw [← D.trivializationOpen_canonicalSection hU]
    exact lineBundlePullbackSectionOpen X X t.hom D.lineBundle D.canonicalSection
  have hM : trivializationOpen M.obj r = t.inv ⁻¹ᵁ U := by
    rw [← D.trivializationOpen_canonicalSection hU]
    exact lineBundlePullbackSectionOpen X X t.inv D.lineBundle D.canonicalSection
  have he : D.lineBundle.sectionOpen tL = (t.hom ⁻¹ᵁ U) ⊓ (t.inv ⁻¹ᵁ U) := by
    change trivializationOpen _ (e.hom.app ⊤ _) = _
    rw [trivializationOpen_mapIso]
    rw [tensorSectionGenerationLocus X
      (⟨_, tensorPow_isLocallyFreeRankOne X L n⟩ : LineBundle X)
      (⟨_, tensorPow_isLocallyFreeRankOne X M n⟩ : LineBundle X),
      trivializationOpen_sectionPow L s hn, trivializationOpen_sectionPow M r hn, hL, hM]
  exact ⟨n + n, by omega, tL, by rw [he]; exact ⟨ht, ht'⟩,
    by rw [he]; exact (haff.preimage t.hom).inf (haff.preimage t.inv)⟩

end Langlands.AlgebraicGeometry.Picard
