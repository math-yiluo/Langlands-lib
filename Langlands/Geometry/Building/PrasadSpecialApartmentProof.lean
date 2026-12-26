import Langlands.Geometry.Building.PrasadSpecialApartmentStatement
import Langlands.Geometry.Building.PrasadUnramifiedStableChambersProof
import Langlands.Geometry.Building.PrasadUnramifiedTransporterProof
import Langlands.Geometry.Building.PrasadStableSubsetProof
import Langlands.Geometry.Building.PrasadApartmentCosetProof
import Langlands.Geometry.Building.LeviSharpTransport
import Langlands.Geometry.Building.KPTorusCharacterFiltration
import Langlands.Geometry.Building.UnramifiedCentralizerNormOneBoundednessProof
import Langlands.Geometry.Building.UnramifiedZeroRootFiltrationBoundedProof
import Langlands.Geometry.Building.MaximalUnramifiedUniformizer
import Langlands.GroupScheme.Rational.BoundedConjugation
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.LocalField.ValuativeInfinite

/-! # Rational transport of special apartments by a connected fixer -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building
namespace PrasadSpecial

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Upstairs

variable {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
  [IsAffineHom H.X.hom] (B : MaximalUnramified.BuildingData F H)

private theorem normalizer_image {n : rationalPoints H} (hn : n ∈ normalizerPoints B.i) :
    n • (B.apartmentMap '' Set.univ) = B.apartmentMap '' Set.univ := by
  let m : normalizerPoints B.i := ⟨n, hn⟩
  have : Mono B.i.hom.hom.left := mono_of_isMaximalSplitTorus B.isMaximalSplitTorus
  let : MulAction (normalizerPoints B.i) B.Apartment :=
    inferInstanceAs (MulAction (normalizerPoints B.i) B.apartment.Apartment)
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hz
    exact ⟨m • x, Set.mem_univ _, (B.normalizer_smul_apartmentMap m x).symm⟩
  · rintro _ ⟨x, -, rfl⟩
    apply Set.mem_smul_set.mpr
    refine ⟨n⁻¹ • B.apartmentMap x, ?_, smul_inv_smul _ _⟩
    exact ⟨m⁻¹ • x, Set.mem_univ _, (B.normalizer_smul_apartmentMap m⁻¹ x).symm⟩

private theorem torus_mem_normalizer (s : rationalPoints B.S.toGrp) :
    rationalPoints.map B.i s ∈ normalizerPoints B.i := by
  apply centralizerPoints_le_normalizerPoints
  rw [← torusCentralizer_carrier_base]
  exact range_le_torusCentralizer B.i _ ⟨s, rfl⟩

private theorem common_image (t : rationalPoints H)
    {R : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} (j : R ⟶ H)
    (p q : R ⟶ B.S.toGrp) (hp : p ≫ B.i = j)
    (hq : q ≫ B.i ≫ (H.innerIso t).hom = j) (s : rationalPoints R) :
    let U := B.apartmentMap '' Set.univ
    rationalPoints.map j s • (U ∩ t • U) = U ∩ t • U := by
  intro U
  have h₁ : rationalPoints.map j s = rationalPoints.map B.i (rationalPoints.map p s) := by
    rw [← hp, rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]; rfl
  have h₂ : rationalPoints.map j s =
      t * rationalPoints.map B.i (rationalPoints.map q s) * t⁻¹ := by
    rw [← hq, rationalPoints.map_apply, Grp.comp_hom_hom, Grp.comp_hom_hom,
      ← Category.assoc, ← Category.assoc, comp_innerIso_hom, constantPoint_self]; rfl
  rw [Set.smul_set_inter]
  congr 1
  · rw [h₁]; exact normalizer_image B (torus_mem_normalizer B _)
  · rw [h₂, mul_smul, inv_smul_smul, mul_smul, show _ • U = U from
      normalizer_image B (torus_mem_normalizer B (rationalPoints.map q s))]

set_option maxHeartbeats 1200000 in
private theorem commute_of_fixes (E : UnramifiedZeroDatum F H) (r : rationalPoints H)
    (hr : r ∈ E.zeroPoints) (X : Set B.ReducedBuilding) (hne : X.Nonempty)
    (hfix : r ∈ B.pointwiseFixer X)
    {R : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    (j : R ⟶ H) (hR : IsSplitTorus R)
    (hX : ∀ s : rationalPoints R, rationalPoints.map j s • X = X)
    (s : rationalPoints R) : Commute r (rationalPoints.map j s) := by
  classical
  let K := inertiaFixedField F
  let v := MaximalUnramified.valuation F
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨y, hy⟩ := hne
  have hB : letI := ValuativeRel.ofValuation v
      IsAlgebraicallyBounded K H.X (B.oneStabilizer y : Set (rationalPoints H)) := by
    have hb := MaximalUnramified.oneStabilizerBounded_of_centralizer_of_zeroRootFiltration
      MaximalUnramified.centralizerNormOneBounded
      MaximalUnramified.zeroRootFiltrationBounded F H B y
    intro f
    obtain ⟨b, hb, h⟩ := hb f
    exact ⟨b, hb, fun a ha => (MaximalUnramified.valuation_isEquiv F _ _).2 (h a ha)⟩
  have hπ : WithZero.log (v (MaximalUnramified.baseUniformizerUnit F : K)) ≠ 0 := by
    have h := MaximalUnramified.orderUnits_baseUniformizerUnit F
    rw [IntegerValuation.orderUnits_toAdd] at h
    change -WithZero.log (v (MaximalUnramified.baseUniformizerUnit F : K)) = 1 at h
    omega
  obtain ⟨I, hI, ⟨e⟩⟩ := hR
  let : Fintype I := Fintype.ofFinite I
  let a := rationalPoints.map e.hom s
  let τ := splitTorus.algebraPointsEquiv (R := CommRingCat.of K) I K
    (rationalCoeffEquiv K _ a)
  have hs : rationalPoints.map j s = rationalPoints.map (e.inv ≫ j)
      (BoundedTorusOrbits.tuplePoint I τ) := by
    have he : BoundedTorusOrbits.tuplePoint I τ = a := by
      simp [BoundedTorusOrbits.tuplePoint, τ]
    rw [he]
    change s ≫ j.hom.hom = (s ≫ e.hom.hom.hom) ≫ (e.inv ≫ j).hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id_assoc]
  rw [hs]
  apply Commute.symm
  apply BoundedTorusOrbits.commute_of_bounded_conjugation_grid I v
    (MaximalUnramified.baseUniformizerUnit F) hπ (e.inv ≫ j) r
    (B.oneStabilizer y : Set (rationalPoints H)) hB
  intro n
  let b := BoundedTorusOrbits.tuplePoint I
    (BoundedTorusOrbits.powerTuple I (MaximalUnramified.baseUniformizerUnit F) n)
  let g := rationalPoints.map (e.inv ≫ j) b
  have hg : g • X = X := by
    unfold g
    rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]
    exact hX (rationalPoints.map e.inv b)
  have hgy : g⁻¹ • y ∈ X := by
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp (show y ∈ g • X by rwa [hg])
    rwa [inv_smul_smul]
  apply B.mem_oneStabilizer.mpr
  refine ⟨(inferInstance : (characterValuationKernel v H).Normal).conj_mem r
    (E.zeroPoints_le_integerCharacterValuationKernel hr) g, ?_⟩
  change (g * r * g⁻¹) • y = y
  rw [mul_smul, mul_smul, B.apartment.mem_pointwiseFixer.mp hfix _ hgy, smul_inv_smul]

end Upstairs

open private extendedAffineHom from Langlands.Geometry.Building.PrasadUnramifiedTransporterStatement
attribute [local instance] extendedAffineHom

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (B : MaximalUnramified.BuildingData F (baseChanged F (inertiaFixedField F) G))
  (A : MaximalUnramified.SemilinearApartmentData B)
  (E : UnramifiedZeroDatum F (baseChanged F (inertiaFixedField F) G))

set_option maxHeartbeats 1200000 in
private theorem centralizes (g : rationalPoints G)
    (t : rationalPoints (baseChanged F (inertiaFixedField F) G))
    {T' : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    (i' : T'.toGrp ⟶ baseChanged F (inertiaFixedField F) G) (e : B.S ≅ T')
    (he : B.i ≫ ((baseChanged F (inertiaFixedField F) G).innerIso t).hom =
      CommGroupScheme.groupHom e.hom ≫ i')
    (hne : ((B.apartmentMap '' Set.univ) ∩ t • (B.apartmentMap '' Set.univ)).Nonempty)
    (hg : rationalExtend F (inertiaFixedField F) G g ∈ E.zeroPoints ⊓ B.pointwiseFixer
      ((B.apartmentMap '' Set.univ) ∩ t • (B.apartmentMap '' Set.univ)))
    {R : CommGroupScheme (Spec (CommRingCat.of F))} (j : R.toGrp ⟶ G)
    (hR : IsSplitTorus R.toGrp)
    (p : baseChanged F (inertiaFixedField F) R.toGrp ⟶ B.S.toGrp)
    (p' : baseChanged F (inertiaFixedField F) R.toGrp ⟶ T'.toGrp)
    (hp : p ≫ B.i = (GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map j)
    (hp' : p' ≫ i' = (GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map j) :
    g ∈ centralizerPoints j := by
  let K := inertiaFixedField F
  let jK := (GroupScheme.baseChange (baseMap F K)).map j
  let q := p' ≫ CommGroupScheme.groupHom e.inv
  have hq : q ≫ B.i ≫ ((baseChanged F K G).innerIso t).hom = jK := by
    rw [he]
    unfold q
    rw [Category.assoc, ← Category.assoc (CommGroupScheme.groupHom e.inv)]
    change p' ≫ CommGroupScheme.groupHom (e.inv ≫ e.hom) ≫ i' = jK
    rw [Iso.inv_hom_id]
    change p' ≫ 𝟙 T'.toGrp ≫ i' = jK
    rw [Category.id_comp]
    exact hp'
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  apply mem_centralizerPoints_of_forall_commute hR j
  intro s
  change g * rationalPoints.map j s = rationalPoints.map j s * g
  apply rationalExtend_injective_of_isAffine F K G
  rw [map_mul, map_mul, GaloisPointComparison.rationalExtend_map]
  exact (commute_of_fixes B E _ hg.1 _ hne hg.2 jK (hR.baseChange (baseMap F K))
    (common_image B t jK p q hp hq) (rationalExtend F K R.toGrp s)).eq

private theorem fixed_image (g : rationalPoints G) (U : Set B.ReducedBuilding) :
    let Y := {z : B.ReducedBuilding | ∀ σ, A.action σ z = z}
    let r := rationalExtend F (inertiaFixedField F) G g
    r • (U ∩ Y) = (r • U) ∩ Y := by
  intro Y r
  have h (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) :
      rationalConjugate F (inertiaFixedField F) G σ r = r := by
    apply (baseChangeCoeffEquiv F (inertiaFixedField F) G).injective
    unfold r
    rw [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_rationalExtend,
      GaloisPoint.conjugate_extend]
  rw [Set.smul_set_inter]
  suffices r • Y = Y by rw [this]
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hz
    intro σ
    rw [A.action_smul, h σ, hy σ]
  · intro z hz
    refine Set.mem_smul_set.mpr ⟨r⁻¹ • z, ?_, smul_inv_smul _ _⟩
    intro σ
    rw [A.action_smul, map_inv, h σ, hz σ]

set_option maxHeartbeats 1200000 in
private theorem correct (t : rationalPoints (baseChanged F (inertiaFixedField F) G))
    (hcoset : HasRationalCosetRepresentatives F (inertiaFixedField F) G
      (E.zeroPoints ⊓ B.pointwiseFixer (B.apartmentMap '' Set.univ)))
    (r : rationalPoints (baseChanged F (inertiaFixedField F) G)) (hr : r ∈ E.zeroPoints)
    (hn : t⁻¹ * r ∈ normalizerPoints B.i)
    (hf : r ∈ B.pointwiseFixer ((B.apartmentMap '' Set.univ) ∩ t • (B.apartmentMap '' Set.univ)))
    (hc : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      r⁻¹ * rationalConjugate F (inertiaFixedField F) G σ r ∈
        E.zeroPoints ⊓ B.pointwiseFixer (B.apartmentMap '' Set.univ)) :
    let U := B.apartmentMap '' Set.univ
    ∃ g : rationalPoints G,
      let s := rationalExtend F (inertiaFixedField F) G g
      s ∈ E.zeroPoints ⊓ B.pointwiseFixer (U ∩ t • U) ∧
      t⁻¹ * s ∈ normalizerPoints B.i ∧ s • U = t • U := by
  intro U
  obtain ⟨u, hu, g, hg⟩ := hcoset r hc
  have hnu : u ∈ normalizerPoints B.i := by
    apply centralizerPoints_le_normalizerPoints
    apply B.apartment.pointwiseFixer_apartment_le_centralizerPoints B.isConnectedReductive
      B.isMaximalSplitTorus
    have hfu := hu.2
    change u ∈ B.apartment.pointwiseFixer (B.apartment.apartmentMap '' Set.univ) at hfu
    simpa only [Set.image_univ] using hfu
  have hn' : t⁻¹ * (r * u) ∈ normalizerPoints B.i := by
    rw [← mul_assoc]
    exact Subgroup.mul_mem _ hn hnu
  refine ⟨g, ?_⟩
  dsimp only
  rw [hg]
  refine ⟨⟨E.zeroPoints.mul_mem hr hu.1, B.apartment.mem_pointwiseFixer.mpr ?_⟩, hn', ?_⟩
  · intro z hz
    rw [mul_smul, B.apartment.mem_pointwiseFixer.mp hu.2 z hz.1]
    exact B.apartment.mem_pointwiseFixer.mp hf z hz
  · have h := normalizer_image B hn'
    rw [mul_smul] at h
    exact inv_smul_eq_iff.mp h

private theorem conjugates {k : Type u} [Field k] {H : GroupScheme (Spec (CommRingCat.of k))}
    {R T : CommGroupScheme (Spec (CommRingCat.of k))} (i : R.toGrp ⟶ H) (j : T.toGrp ⟶ H)
    (e : R ≅ T) (t s : rationalPoints H)
    (he : i ≫ (H.innerIso t).hom = CommGroupScheme.groupHom e.hom ≫ j)
    (hn : t⁻¹ * s ∈ normalizerPoints i) :
    ∃ e' : R ≅ T, i ≫ (H.innerIso s).hom = CommGroupScheme.groupHom e'.hom ≫ j := by
  obtain ⟨a, ha⟩ := hn
  refine ⟨a ≪≫ e, ?_⟩
  change i ≫ (H.innerIso (t⁻¹ * s)).hom = CommGroupScheme.groupHom a.hom ≫ i at ha
  rw [← mul_inv_cancel_left t s, innerIso_mul_hom, ← Category.assoc, ha, Category.assoc, he]
  exact (Category.assoc (CommGroupScheme.groupHom a.hom) (CommGroupScheme.groupHom e.hom) j).symm

open Langlands.BruhatTits.IntegralModels

set_option maxHeartbeats 1600000 in
private theorem withModel (hG : IsConnectedReductive G)
    (t : rationalPoints (baseChanged F (inertiaFixedField F) G)) (Ω : Set B.Apartment)
    (hne : Ω.Nonempty) (hb : ∀ a : B.Apartment →ᵃ[ℝ] ℝ, BddAbove (a '' Ω))
    (hstable : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F, A.apartment σ '' Ω = Ω) :
    let U := B.apartmentMap '' Set.univ
    let Y := {z : B.ReducedBuilding | ∀ σ, A.action σ z = z}
    B.apartmentMap '' Ω ⊆ t • U →
    HasRationalCosetRepresentatives F (inertiaFixedField F) G (E.zeroPoints ⊓ B.pointwiseFixer U) →
    (∃ r ∈ E.zeroPoints, t⁻¹ * r ∈ normalizerPoints B.i ∧ r ∈ B.pointwiseFixer (U ∩ t • U) ∧
      ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
        r⁻¹ * rationalConjugate F (inertiaFixedField F) G σ r ∈ E.zeroPoints ⊓ B.pointwiseFixer U) →
    ∃ (M : RelativeComponentModelData ↥𝒪[F] F G) (hZ : IsTorus B.centralizer.Z),
      M.neutral.integralPoints = (⨅ x ∈ Ω, B.moyPrasad hZ x 0).comap
        (rationalExtend F (inertiaFixedField F) G) ∧
      ∃ g ∈ M.neutral.integralPoints,
        let r := rationalExtend F (inertiaFixedField F) G g
        r ∈ E.zeroPoints ⊓ B.pointwiseFixer (U ∩ t • U) ∧
        r • U = t • U ∧ r • (U ∩ Y) = (t • U) ∩ Y ∧ t⁻¹ * r ∈ normalizerPoints B.i := by
  intro U Y hsub hcoset ht
  obtain ⟨r, hr, hn, hf₀, hc⟩ := ht
  obtain ⟨g, hg, hn', hU⟩ := correct B E t hcoset r hr hn hf₀ hc
  obtain ⟨M, N, _, _, hN, hM, hZ, hpoint⟩ := prasadStableSubset F G hG B A E Ω hne hb hstable
  refine ⟨M, hZ, ?_, g, ?_, hg, hU, ?_, hn'⟩
  · rw [hM, hpoint]
  · rw [hM, hN]
    refine ⟨hg.1, B.apartment.mem_pointwiseFixer.mpr ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact B.apartment.mem_pointwiseFixer.mp hg.2 _ ⟨⟨z, Set.mem_univ _, rfl⟩, hsub ⟨z, hz, rfl⟩⟩
  · exact (fixed_image B A g U).trans (congrArg (· ∩ Y) hU)

end PrasadSpecial

open PrasadSpecial UnramifiedBuildingDescent
open private extendedAffineHom from Langlands.Geometry.Building.PrasadUnramifiedTransporterStatement
attribute [local instance] extendedAffineHom

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 4400000 in
/-- The stable chambers give transport modulo the whole-apartment zero fixer.
Correct within that fixer, and then use bounded conjugation on the intersection. -/
theorem prasadSpecialApartment : PrasadSpecialApartmentStatement.{u} := by
  intro F _ _ _ _ G hG S iS hiS T iT f hf hclosed
  let affine : IsAffineHom G.X.hom := hG.isAffineHom
  intro hiT
  have monoT : Mono ((GroupScheme.baseChange
      (algebraBaseMap F (inertiaFixedField F))).map iT).hom.hom.left :=
    mono_of_isMaximalSplitTorus hiT
  intro D C h6 hD hGK S' iS' hiS' T' iT' f' hf' hclosed' hiT' e t he
    B A U Y E Ω hne hb hstable hsub
  have : Mono B.i.hom.hom.left := monoT
  have hcommon : (U ∩ t • U).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨B.apartmentMap x, ⟨x, Set.mem_univ _, rfl⟩, hsub ⟨x, hx, rfl⟩⟩
  obtain ⟨x, y, hx, hy, hch⟩ := prasadUnramifiedStableChambers F G hG S iS hiS T iT f hf hclosed
    hiT D C h6 hD hGK S' iS' hiS' T' iT' f' hf' hclosed' hiT' e t he
  have ht := prasadUnramifiedTransporter F G B A E t x y hx hy hch hcommon
  have : Smooth G.X.hom := hG.smooth
  have hcoset := prasadApartmentCoset F G T iT hclosed B A rfl E
  obtain ⟨M, hZ, hM, g, hgm, hg, hU, hY, hn'⟩ :=
    withModel B A E hG t Ω hne hb hstable hsub hcoset ht
  refine ⟨M, hZ, hM, g, hgm, hg, hU, hY, ?_, ?_⟩
  · exact conjugates (T := (CommGroupScheme.baseChange
      (algebraBaseMap F (inertiaFixedField F))).obj T') B.i _ e t _ he hn'
  · intro R j hR p p' hp hp'
    let b := GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))
    have hpK := (b.map_comp (CommGroupScheme.groupHom p) iT).symm.trans (congrArg b.map hp)
    have hpK' := (b.map_comp (CommGroupScheme.groupHom p') iT').symm.trans (congrArg b.map hp')
    exact centralizes (T' := (CommGroupScheme.baseChange
      (algebraBaseMap F (inertiaFixedField F))).obj T') (R := R) B E g t _ e he hcommon hg j hR
      _ _ hpK hpK'

end Langlands.Geometry.Building
