import Langlands.Geometry.Building.PrasadUnramifiedStableChambersStatement
import Langlands.Geometry.Building.UnramifiedSpecialApartmentChamberProof
import Langlands.Geometry.Building.IntegerValuationBuildingBasedTransport
import Langlands.Geometry.Building.ConjugateApartmentGaloisComparison
import Langlands.Geometry.Building.CrossTorusAffineRoots
import Langlands.Geometry.Building.AnisotropicGaloisFixedTranslations

/-! # The two stable chambers for special apartment transport -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open AffineRootSystem AffineRootSystem.GalleryGeometry

private theorem pull_back_exists {X Y : Type*} (j : X ≃ Y) {P : Y → Prop}
    (h : ∃ z, P z) : ∃ y, P (j y) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨j.symm z, by rwa [j.apply_symm_apply]⟩

private theorem facetRel_of_stable_image {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] {Ψ : Set (A →ᵃ[ℝ] ℝ)} {x : A} {a : A ≃ᵃ[ℝ] A}
    (h : a '' facet Ψ x = facet Ψ x) : facetRel Ψ x (a x) := by
  change a x ∈ facet Ψ x
  rw [← h]
  exact ⟨x, mem_facet_self Ψ x, rfl⟩

namespace KPApartmentData

variable {k : Type u} [Field k]
  {S S' : CommGroupScheme (Spec (CommRingCat.of k))}
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ G} {j : S'.toGrp ⟶ H}
  [Mono i.hom.hom.left] [Mono j.hom.hom.left]
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {ω : kˣ → ℝ} (D : KPApartmentData i ω)
  (e : S ≅ S') (f : G ≅ H)
  (h : i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ j)

/-- A regular transported point comes from a regular point. -/
theorem isRegular_of_apartmentTransportEquiv {x : D.Apartment}
    (hx : IsRegular (D.transport e f h).affineRoots (D.apartmentTransportEquiv e f h x)) :
    IsRegular D.affineRoots x := by
  intro ψ hψ
  have hp := hx _ ((D.mem_affineRoots_transport_iff e f h ψ).mpr hψ)
  rwa [D.affineFunctionalTransportEquiv_apply_map] at hp

/-- Equality of affine-root signs pulls back across an apartment transport. -/
theorem facetRel_of_apartmentTransportEquiv {x y : D.Apartment}
    (hxy : facetRel (D.transport e f h).affineRoots (D.apartmentTransportEquiv e f h x)
      (D.apartmentTransportEquiv e f h y)) : facetRel D.affineRoots x y := by
  intro ψ hψ
  have hp := hxy _ ((D.mem_affineRoots_transport_iff e f h ψ).mpr hψ)
  rwa [D.affineFunctionalTransportEquiv_apply_map, D.affineFunctionalTransportEquiv_apply_map] at hp

end KPApartmentData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

open KPApartmentData

section
open private extendedAffine from Langlands.Geometry.Building.ConjugateApartmentGaloisComparison
attribute [local instance] extendedAffine

/-- Express the two stable facets in the first chart. The discrepancy
between the coefficient conjugate of the transporter and the transporter
itself acts on the left of the coefficient action. -/
private theorem stable_facets_in_source (k K : Type u) [Field k] [Field K] [Algebra k K]
    {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (i : T.toGrp ⟶ G) (i' : T'.toGrp ⟶ G)
    [Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map i).hom.hom.left]
    [Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map i').hom.hom.left]
    {ω : Kˣ → ℝ}
    (D : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap k K)).map i) ω)
    (hD : GaloisStable k K i D)
    (e : (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T')
    (t : rationalPoints (baseChanged k K G))
    (he : (GroupScheme.baseChange (algebraBaseMap k K)).map i ≫
      (GroupScheme.innerIso (baseChanged k K G) t).hom =
      CommGroupScheme.groupHom e.hom ≫ (GroupScheme.baseChange (algebraBaseMap k K)).map i')
    (E : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T')
      ((GroupScheme.baseChange (algebraBaseMap k K)).map i') ω)
    (hEeq : E = D.transport e (GroupScheme.innerIso (baseChanged k K G) t) he) :
    ∀ (hE : GaloisStable k K i' E),
      (∃ x : D.Apartment, IsRegular D.affineRoots x ∧ ∀ σ : K ≃ₐ[k] K,
        galoisAffineAction k K i D hD σ '' facet D.affineRoots x = facet D.affineRoots x) →
      (∃ z : E.Apartment, IsRegular E.affineRoots z ∧ ∀ σ : K ≃ₐ[k] K,
        galoisAffineAction k K i' E hE σ '' facet E.affineRoots z = facet E.affineRoots z) →
      ∃ x y : D.Apartment, IsRegular D.affineRoots x ∧ IsRegular D.affineRoots y ∧
      ∀ σ : K ≃ₐ[k] K,
      ∃ (d : normalizerPoints (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
          ((GroupScheme.baseChange (algebraBaseMap k K)).map i))
        (a : D.Apartment ≃ᵃ[ℝ] D.Apartment),
        d.val = t⁻¹ * rationalConjugate k K G σ t ∧
        a ∈ rootStabilizer D.affineRoots ∧ (∀ z, a z = galoisAction k K i D hD σ z) ∧
        facetRel D.affineRoots x (a x) ∧ facetRel D.affineRoots y (d • a y) := by
  subst E
  intro hE hsrc htgt
  let p := GroupScheme.innerIso (baseChanged k K G) t
  let E := D.transport e p he
  let j := D.apartmentTransportEquiv e p he
  obtain ⟨x, hx', hx⟩ := hsrc
  obtain ⟨y, hy', hy⟩ := pull_back_exists j htgt
  refine ⟨x, y, hx', D.isRegular_of_apartmentTransportEquiv e p he hy', ?_⟩
  intro σ
  let d := transporterDifferenceNormalizer (torusIsoGaloisTransport k K σ e) e
    (rationalConjugate k K G σ t) t (conjugateTorusSquare_galois k K i i' σ e t he) he
  have ha := mem_rootStabilizer_galoisAffineAction k K i D hD σ
  refine ⟨d, galoisAffineAction k K i D hD σ, rfl, ha,
    galoisAffineAction_apply k K i D hD σ, ?_, ?_⟩
  · exact facetRel_of_stable_image (a := galoisAffineAction k K i D hD σ) (x := x) (hx σ)
  have hs := facetRel_of_stable_image (a := galoisAffineAction k K i' E hE σ) (x := j y) (hy σ)
  have ht : galoisAffineAction k K i' E hE σ (j y) =
      j (d • galoisAffineAction k K i D hD σ y) :=
    (galoisAction_apartmentTransport_inner k K i i' e t he D hD hE σ y).trans
      (D.conjugateApartmentIdentification_transport (torusIsoGaloisTransport k K σ e) e
        (rationalConjugate k K G σ t) t (conjugateTorusSquare_galois k K i i' σ e t he) he
        (galoisAction k K i D hD σ y))
  rw [ht] at hs
  exact D.facetRel_of_apartmentTransportEquiv e p he hs

end

open private extendedAffineHom from Langlands.Geometry.Building.PrasadUnramifiedTransporterStatement
attribute [local instance] extendedAffineHom

/-- The stable chamber inputs in the original and conjugate special apartments,
both expressed on the original apartment. -/
theorem prasadUnramifiedStableChambers : PrasadUnramifiedStableChambersStatement.{u} := by
  intro F _ _ _ _ G hG S iS hiS T iT f hf hclosed
  let affine : IsAffineHom G.X.hom := hG.isAffineHom
  intro hiT
  have monoT : Mono ((GroupScheme.baseChange
      (algebraBaseMap F (inertiaFixedField F))).map iT).hom.hom.left :=
    mono_of_isMaximalSplitTorus hiT
  intro D C h6 hD hGK S' iS' hiS' T' iT' f' hf' hclosed' hiT' e t he
  have monoT' : Mono ((GroupScheme.baseChange
      (algebraBaseMap F (inertiaFixedField F))).map iT').hom.hom.left :=
    mono_of_isMaximalSplitTorus hiT'
  have hsrc := unramifiedSpecialApartmentChamber F G hG S iS hiS T iT f hf
    hclosed hiT D C h6 hD
  let p := GroupScheme.innerIso (baseChanged F (inertiaFixedField F) G) t
  let E := D.transport e p he
  let C' := C.basedTransport e p he
  have h6' : IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation F) E C' :=
    h6.transport_basedIso (MaximalUnramified.valuation F) C C' e p he
  have hE : GaloisStable F (inertiaFixedField F) iT' E :=
    galoisStable_transport_inner F (inertiaFixedField F) iT iT' e t he D hD
  have htgt := unramifiedSpecialApartmentChamber F G hG S' iS' hiS' T' iT' f' hf'
    hclosed' hiT' E C' h6' hE
  have h := stable_facets_in_source F (inertiaFixedField F) iT iT' D hD e t he E rfl hE
  have h' := h hsrc htgt
  dsimp +instances only [UnramifiedBuildingDescent.semilinearData, id,
    UnramifiedBuildingDescent.buildingData, galoisQuotientActionData,
    IntegerValuationBuildingData.Apartment, baseChanged, baseMap, algebraBaseMap] at h' ⊢
  set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      with_reducible_and_instances exact h'

end Langlands.Geometry.Building
