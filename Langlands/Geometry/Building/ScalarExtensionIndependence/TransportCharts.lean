import Langlands.Geometry.Building.ScalarExtensionIndependence.SplittingFieldExtension
import Langlands.Geometry.Building.ScalarExtensionIndependence.TowerCoherence

/-! # Affine charts, transports and tower comparisons of apartments -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

namespace KPApartmentData

section Affine

variable {k k' : Type u} [Field k] [Field k']
  {S S' : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] {ω : kˣ → ℝ}
  {T : CommGroupScheme (Spec (CommRingCat.of k'))}
  {H : GroupScheme (Spec (CommRingCat.of k'))} [IsAffineHom H.X.hom]
  {j : T.toGrp ⟶ H} [Mono j.hom.hom.left] {ω' : k'ˣ → ℝ}
  (D : KPApartmentData i ω) (E : KPApartmentData j ω')

/-- A map of apartments given on translates of one point by a linear map of representatives
is given by the same linear map on translates of every point. -/
theorem vadd_of_basepoint (β : D.Apartment → E.Apartment) (c : D.Apartment)
    (lin : V S →ₗ[ℝ] V T)
    (hβ : ∀ w : V S, (β ((rootAnnihilator i).mkQ w +ᵥ c)).val = lin w +ᵥ (β c).val)
    (x : D.Apartment) (w : V S) :
    β ((rootAnnihilator i).mkQ w +ᵥ x) = (rootAnnihilator j).mkQ (lin w) +ᵥ β x := by
  obtain ⟨w', hw'⟩ := Submodule.Quotient.mk_surjective _ (x -ᵥ c)
  have hx : x = (rootAnnihilator i).mkQ w' +ᵥ c := by
    rw [show (rootAnnihilator i).mkQ w' = x -ᵥ c from hw', vsub_vadd]
  apply Apartment.ext
  rw [hx, vadd_vadd, ← map_add, hβ, Submodule.mkQ_apply, val_mk_vadd, hβ, map_add, add_vadd]

end Affine

section Transport

variable {k : Type u} [Field k]
  {S S' : CommGroupScheme (Spec (CommRingCat.of k))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {i : S.toGrp ⟶ G} {j : S'.toGrp ⟶ H} [Mono i.hom.hom.left] [Mono j.hom.hom.left]
  {ω : kˣ → ℝ} (D : KPApartmentData i ω) (e : S ≅ S') (f : G ≅ H)
  (h : i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ j)

/-- The inverse of the apartment transport on translates. -/
theorem apartmentTransportEquiv_symm_vadd (v : V S') (y : (D.transport e f h).Apartment) :
    (D.apartmentTransportEquiv e f h).symm ((rootAnnihilator j).mkQ v +ᵥ y) =
      (rootAnnihilator i).mkQ ((cocharacterRealCongr e).symm v) +ᵥ
        (D.apartmentTransportEquiv e f h).symm y := by
  apply (D.apartmentTransportEquiv e f h).injective
  rw [Equiv.apply_symm_apply, apartmentTransportEquiv_vadd, Equiv.apply_symm_apply,
    Submodule.mkQ_apply, Submodule.mkQ_apply, translationSpaceTransportEquiv_mk,
    LinearEquiv.apply_symm_apply]

/-- The inverse of the building transport intertwines the actions through the inverse
isomorphism. -/
theorem reducedBuildingTransportEquiv_symm_smul (g : rationalPoints H)
    (q : (D.transport e f h).ReducedBuilding) :
    (D.reducedBuildingTransportEquiv e f h).symm (g • q) =
      rationalPoints.map f.inv g • (D.reducedBuildingTransportEquiv e f h).symm q := by
  apply (D.reducedBuildingTransportEquiv e f h).injective
  rw [Equiv.apply_symm_apply, reducedBuildingTransportEquiv_smul, Equiv.apply_symm_apply]
  congr 1
  change g = (g ≫ f.inv.hom.hom) ≫ f.hom.hom.hom
  simp only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom,
    Category.comp_id]

/-- The inverse of the building transport on apartment points. -/
theorem reducedBuildingTransportEquiv_symm_apartmentMap (y : (D.transport e f h).Apartment) :
    (D.reducedBuildingTransportEquiv e f h).symm ((D.transport e f h).apartmentMap y) =
      D.apartmentMap ((D.apartmentTransportEquiv e f h).symm y) := by
  apply (D.reducedBuildingTransportEquiv e f h).injective
  rw [Equiv.apply_symm_apply, reducedBuildingTransportEquiv_apartmentMap, Equiv.apply_symm_apply]

end Transport

end KPApartmentData

/-- The inverse of real cocharacter transport on pure tensors. -/
theorem cocharacterRealCongr_symm_tmul {k : Type u} [Field k]
    {T T' : CommGroupScheme (Spec (CommRingCat.of k))} (e : T ≅ T') (r : ℝ)
    (ν : cocharacterLattice T') :
    (cocharacterRealCongr e).symm (r ⊗ₜ[ℤ] ν) = r ⊗ₜ[ℤ] (ν ≫ e.inv) := by
  apply (cocharacterRealCongr e).injective
  rw [LinearEquiv.apply_symm_apply, cocharacterRealCongr_tmul, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The identity of a split torus is a largest split subtorus. -/
theorem isLargestSplitSubtorus_id {k : Type u} [Field k]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom T.toGrp.X.hom]
    (hT : IsSplitTorus T.toGrp) : IsLargestSplitSubtorus (𝟙 T.toGrp) := by
  refine ⟨⟨hT, ?_⟩, fun B f _ => ⟨f, Category.comp_id f, fun g hg => ?_⟩⟩
  · change IsClosedImmersion (𝟙 T.toGrp.X.left)
    infer_instance
  · rw [← hg, Category.comp_id]

end Langlands.Geometry.Building
