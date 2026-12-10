import Langlands.Analysis.SeveralComplex.CartanCube.GlobalChart
import Langlands.Cohomology.ArtinComparison.ComplexCartanPolydiscSectionLifting

/-! # Polynomial coordinates on complex affine space

The homeomorphism `complexAffineCoordinateHomeomorph ι` from the complex points of affine space
`complexAffineSpaceOfCoordinates ι` to `ι → ℂ` is the polynomial coordinate map `polyCoord` for
the identification of the global functions of affine space with the polynomial ring
(`complexAffineCoordinateHomeomorph_apply`). -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace Set Filter _root_.Topology CategoryTheory
open Langlands.Cohomology.ArtinComparison _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold

/-- Transporting a homeomorphism along an equality of topologies on its source does not change
the underlying function. -/
theorem coe_eqMpr_homeomorph {α β : Type*} [TopologicalSpace β] {t₁ t₂ : TopologicalSpace α}
    (ht : t₁ = t₂) (h : (@Homeomorph α β t₁ _) = (@Homeomorph α β t₂ _))
    (H : @Homeomorph α β t₂ _) : ⇑(Eq.mpr h H) = ⇑H := by
  subst ht
  rfl

instance : IsAffine complexBasePoint.left := inferInstanceAs (IsAffine (Spec (.of ℂ)))

/-- Affine space over the complex base point is the spectrum of the polynomial ring. -/
def complexAffineSpecIso (ι : Type) :
    ringTest ℂ (MvPolynomial ι ℂ) ≅ complexAffineSpaceOfCoordinates ι :=
  Over.isoMk (AffineSpace.SpecIso ι (CommRingCat.of ℂ)).symm (by
    change (AffineSpace.SpecIso ι (CommRingCat.of ℂ)).inv ≫
      ((𝔸(ι; Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) ≫ 𝟙 _) = _
    rw [Category.comp_id, AffineSpace.SpecIso_inv_over]
    rfl)

/-- The global functions of complex affine space form the polynomial ring in its coordinates. -/
def complexAffineCoordinateAlgEquiv (ι : Type) :
    MvPolynomial ι ℂ ≃ₐ[ℂ] AffineCoordinateRing ℂ (complexAffineSpaceOfCoordinates ι) :=
  (spectrumCoordinateAlgEquiv ℂ (MvPolynomial ι ℂ)).symm.trans
    (affineCoordinateAlgEquiv ℂ (complexAffineSpecIso ι).symm)

/-- `complexAffineCoordinateHomeomorph` is the polynomial coordinate map. -/
theorem complexAffineCoordinateHomeomorph_apply (ι : Type)
    (y : complexPoints (complexAffineSpaceOfCoordinates ι)) :
    complexAffineCoordinateHomeomorph ι y = polyCoord (complexAffineCoordinateAlgEquiv ι) y := by
  have ht := schemePointTopology_eq_affine ℂ (complexAffineSpaceOfCoordinates ι) ℂ
  have hc := coe_eqMpr_homeomorph ht
    (congrArg (fun t => @Homeomorph (RingPoint ℂ (complexAffineSpaceOfCoordinates ι) ℂ)
      (ι → ℂ) t _) ht)
    ((affineSchemePointIsoHomeomorph ℂ ℂ (complexAffineSpecIso ι).symm).trans
      ((affineSchemePointHomeomorph ℂ (ringTest ℂ (MvPolynomial ι ℂ)) ℂ).trans
        ((AlgPoint.congr (spectrumCoordinateAlgEquiv ℂ (MvPolynomial ι ℂ))).trans
          (AlgPoint.polynomialPointHomeomorph (R := ℂ) (S := ℂ) ι))))
  refine (congrFun hc y).trans ?_
  funext j
  rw [polyCoord_apply]
  have h1 := affineSchemePointIsoHomeomorph_apply ℂ ℂ (complexAffineSpecIso ι).symm
    (show RingPoint ℂ (complexAffineSpaceOfCoordinates ι) ℂ from y)
  erw [Homeomorph.trans_apply, h1]
  exact congrArg (fun q : AlgPoint ℂ (AffineCoordinateRing ℂ (ringTest ℂ (MvPolynomial ι ℂ))) ℂ =>
      q ((spectrumCoordinateAlgEquiv ℂ (MvPolynomial ι ℂ)).symm (MvPolynomial.X j)))
    (affineSchemePointEquiv_natural (f := (complexAffineSpecIso ι).inv)
      (p := (show RingPoint ℂ (complexAffineSpaceOfCoordinates ι) ℂ from y)))

end Langlands.Analysis.SeveralComplex.CartanCube

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace Set Filter _root_.Topology CategoryTheory
open Langlands.Cohomology.ArtinComparison _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold

section Relative

variable {B : Over (Spec (.of ℂ))} [IsAffine B.left] {ι : Type} (κ : Type)
  (Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] AffineCoordinateRing ℂ B)

/-- The coordinate functions of the relative affine space `affineSpaceOver κ B`: the fibre
coordinates `coord k`, and the pullbacks along the projection of the base coordinates `Φ (X j)`. -/
def relCoordFun : κ ⊕ ι → AffineCoordinateRing ℂ (affineSpaceOver κ B) :=
  Sum.elim (fun k => (AffineSpace.coord B.left k : Γ(𝔸(κ; B.left), ⊤)))
    (fun j => affineCoordinatePullback ℂ (affineSpaceOverProj κ B) (Φ (MvPolynomial.X j)))

/-- Over an affine base, the global functions of affine space are polynomials in the fibre
coordinates with coefficients pulled back from the base. -/
theorem bijective_eval₂Hom_coord (S : Scheme.{0}) [IsAffine S] :
    Function.Bijective (MvPolynomial.eval₂Hom ((𝔸(κ; S) ↘ S).appTop).hom
      (AffineSpace.coord S : κ → Γ(𝔸(κ; S), ⊤))) := by
  have h := AffineSpace.isoOfIsAffine_hom_appTop (n := κ) (S := S)
  have e : CommRingCat.ofHom (MvPolynomial.eval₂Hom ((𝔸(κ; S) ↘ S).appTop).hom
      (AffineSpace.coord S)) = inv (Scheme.ΓSpecIso _).hom ≫
        (AffineSpace.isoOfIsAffine κ S).hom.appTop := by
    rw [h, IsIso.inv_hom_id_assoc]
  have : IsIso (CommRingCat.ofHom (MvPolynomial.eval₂Hom ((𝔸(κ; S) ↘ S).appTop).hom
      (AffineSpace.coord S))) := by
    have : IsIso (AffineSpace.isoOfIsAffine κ S).hom.appTop :=
      inferInstanceAs (IsIso ((AffineSpace.isoOfIsAffine κ S).hom.app ⊤))
    rw [e]; infer_instance
  exact ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (MvPolynomial.eval₂Hom
    ((𝔸(κ; S) ↘ S).appTop).hom (AffineSpace.coord S)))

/-- The base coordinate ring map `Φ`, with values in the global functions of the base scheme. -/
def baseRingHom : MvPolynomial ι ℂ →+* Γ(B.left, ⊤) :=
  (Φ : MvPolynomial ι ℂ →+* AffineCoordinateRing ℂ B)

/-- Evaluation of polynomials at the coordinate functions of the relative affine space, with values
in its global functions. -/
def relEvalHom : MvPolynomial (κ ⊕ ι) ℂ →+* Γ(𝔸(κ; B.left), ⊤) :=
  (MvPolynomial.aeval (R := ℂ) (relCoordFun κ Φ)).toRingHom

theorem relEvalHom_eq :
    relEvalHom κ Φ =
      (MvPolynomial.eval₂Hom ((𝔸(κ; B.left) ↘ B.left).appTop).hom
        (AffineSpace.coord B.left : κ → Γ(𝔸(κ; B.left), ⊤))).comp
        ((MvPolynomial.map (baseRingHom Φ)).comp
          (MvPolynomial.sumAlgEquiv ℂ κ ι : MvPolynomial (κ ⊕ ι) ℂ →+*
            MvPolynomial κ (MvPolynomial ι ℂ))) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have h1 : baseRingHom Φ (MvPolynomial.C a) = affineCoordinateMap ℂ B a := Φ.commutes a
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe, MvPolynomial.sumAlgEquiv_C_inl,
      MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, h1]
    show (MvPolynomial.aeval (R := ℂ) (relCoordFun κ Φ)) (MvPolynomial.C a) = _
    rw [MvPolynomial.aeval_C]
    exact (congrArg (fun g : ℂ →+* AffineCoordinateRing ℂ (affineSpaceOver κ B) => g a)
      (affineCoordinateMap_natural ℂ (affineSpaceOverProj κ B))).symm
  · rintro (k | j)
    · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe,
        MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      show (MvPolynomial.aeval (R := ℂ) (relCoordFun κ Φ)) (MvPolynomial.X (Sum.inl k)) = _
      rw [MvPolynomial.aeval_X]
      rfl
    · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe,
        MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
      show (MvPolynomial.aeval (R := ℂ) (relCoordFun κ Φ)) (MvPolynomial.X (Sum.inr j)) = _
      rw [MvPolynomial.aeval_X]
      rfl

theorem bijective_aeval_relCoordFun :
    Function.Bijective (MvPolynomial.aeval (R := ℂ) (relCoordFun κ Φ)) := by
  change Function.Bijective (relEvalHom κ Φ)
  rw [relEvalHom_eq, RingHom.coe_comp, RingHom.coe_comp]
  exact (bijective_eval₂Hom_coord κ B.left).comp
    ((MvPolynomial.mapEquiv κ Φ.toRingEquiv).bijective.comp
      (MvPolynomial.sumAlgEquiv ℂ κ ι).bijective)

/-- The polynomial coordinates of the relative affine space `affineSpaceOver κ B`, in the fibre
variables `κ` and the base variables `ι`. -/
def relPolyEquiv : MvPolynomial (κ ⊕ ι) ℂ ≃ₐ[ℂ] AffineCoordinateRing ℂ (affineSpaceOver κ B) :=
  AlgEquiv.ofBijective _ (bijective_aeval_relCoordFun κ Φ)

theorem relPolyEquiv_X (i : κ ⊕ ι) :
    relPolyEquiv κ Φ (MvPolynomial.X i) = relCoordFun κ Φ i :=
  MvPolynomial.aeval_X _ _

/-- The base coordinates of a point of the relative affine space are the polynomial coordinates
of its projection. -/
theorem polyCoord_relPolyEquiv_inr (y : complexPoints (affineSpaceOver κ B)) (j : ι) :
    polyCoord (relPolyEquiv κ Φ) y (Sum.inr j) =
      polyCoord Φ (complexPointMap (affineSpaceOverProj κ B) y) j := by
  rw [polyCoord_apply, polyCoord_apply, relPolyEquiv_X]
  change _ = affineSchemePointEquiv ℂ B ℂ
    ((show RingPoint ℂ (affineSpaceOver κ B) ℂ from y) ≫ affineSpaceOverProj κ B) _
  rw [affineSchemePointEquiv_natural]
  rfl

end Relative

end Langlands.Analysis.SeveralComplex.CartanCube
