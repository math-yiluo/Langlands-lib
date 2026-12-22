import Langlands.Stabilization.Elliptic.FirstObstructionDiscrepancy
import Langlands.Stabilization.Elliptic.FirstObstructionProduct
import Langlands.Stabilization.Elliptic.FirstObstructionLocallyConstant
import Langlands.Endoscopy.LocalDuality.AbelianH1

/-! # Existence and uniqueness of the first obstruction class -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic.RegularDatum

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global Endoscopy Endoscopy.LocalDuality

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (r : RegularDatum F G)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

/-! ### Galois conjugation on points over the geometric adeles -/

/-- Galois conjugation commutes with the diagonal embedding of `F̄`-points. -/
theorem conjugate_geometricDiagonal (H : GroupScheme (Spec (CommRingCat.of F))) (σ : Γ)
    (x : Lie.AffinePoints H K) :
    TensorGaloisPoint.conjugate F K (Adeles F) H σ (geometricDiagonal F H x) =
      geometricDiagonal F H (Lie.affineMap H σ.toAlgHom x) := by
  unfold geometricDiagonal TensorGaloisPoint.conjugate
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  congr 1

/-- Galois conjugation commutes with postcomposition by a morphism of schemes. -/
theorem conjugate_comp {H H' : GroupScheme (Spec (CommRingCat.of F))} (f : H.X ⟶ H'.X)
    (σ : Γ) (x : OverAdeles F H) :
    TensorGaloisPoint.conjugate F K (Adeles F) H' σ (x ≫ f) =
      TensorGaloisPoint.conjugate F K (Adeles F) H σ x ≫ f := by
  simp only [TensorGaloisPoint.conjugate, Lie.affineMap_apply, Category.assoc]

theorem derivedImage_apply (x : OverAdeles F r.D) : r.derivedImage x = x ≫ r.d.hom.hom := rfl

theorem derivedImage_conjugate (σ : Γ) (x : OverAdeles F r.D) :
    r.derivedImage (TensorGaloisPoint.conjugate F K (Adeles F) r.D σ x) =
      TensorGaloisPoint.conjugate F K (Adeles F) G σ (r.derivedImage x) := by
  rw [derivedImage_apply, derivedImage_apply, conjugate_comp]

theorem derivedImage_geometricDiagonal (h : Lie.AffinePoints r.D K) :
    r.derivedImage (geometricDiagonal F r.D h) = geometricDiagonal F G (h ≫ r.d.hom.hom) := by
  rw [derivedImage_apply, geometricDiagonal_apply, geometricDiagonal_apply, Category.assoc]

/-- The diagonal embedding is injective on points of an affine group. -/
theorem geometricDiagonal_injective (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] : Function.Injective (geometricDiagonal F H) :=
  CocharacterDatum.affineMap_injective _
    (Algebra.TensorProduct.includeLeft_injective
      (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F))

/-- Conjugation by `σ ⊗ 1` on `ψ` of a point of `G₀` over the geometric adeles is conjugation by
the diagonal image of a discrepancy after conjugating the point of `G₀`. -/
theorem adelicIso_conjugate (hG : IsConnectedReductive G) {σ : Γ}
    {h : Lie.AffinePoints r.D K} (hh : r.IsDiscrepancy σ h) (y : OverAdeles F r.G₀) :
    TensorGaloisPoint.conjugate F K (Adeles F) G σ (r.adelicIso y) =
      geometricDiagonal F G (h ≫ r.d.hom.hom) *
        r.adelicIso (TensorGaloisPoint.conjugate F K (Adeles F) r.G₀ σ y) *
        (geometricDiagonal F G (h ≫ r.d.hom.hom))⁻¹ := by
  let c := (algSpec (CommRingCat.of F)).map
    (CommAlgCat.ofHom (TensorGaloisPoint.coefficientConjugate F K (Adeles F) σ)).op
  have hcomm : (TensorGaloisPoint.coefficientConjugate F K (Adeles F) σ).comp
      (Algebra.TensorProduct.includeLeft : K →ₐ[F] B) =
      (Algebra.TensorProduct.includeLeft : K →ₐ[F] B).comp σ.toAlgHom := by
    ext x
    simp [TensorGaloisPoint.coefficientConjugate_tmul]
  have hspec : c ≫ adelicStructure F = adelicStructure F ≫
      (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op := by
    simp only [c, adelicStructure, ← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp, hcomm]
  have h1 : TensorGaloisPoint.conjugate F K (Adeles F) G σ (r.adelicIso y) =
      r.ψ.toFun (c ≫ adelicStructure F)
        (TensorGaloisPoint.conjugate F K (Adeles F) r.G₀ σ y) := by
    rw [TensorGaloisPoint.conjugate, TensorGaloisPoint.conjugate, Lie.affineMap_apply,
      Lie.affineMap_apply]
    exact (r.ψ.naturality c (adelicStructure F) y).symm
  rw [h1, hspec, r.discrepancy_comp hG hh]
  rfl

/-- Galois conjugation of `transport`, through a discrepancy. -/
theorem transport_conjugate (hG : IsConnectedReductive G) {σ : Γ}
    {h : Lie.AffinePoints r.D K} (hh : r.IsDiscrepancy σ h)
    (t : OverAdeles F r.a.scTorus.toGrp) :
    r.transport (TensorGaloisPoint.conjugate F K (Adeles F) r.a.scTorus.toGrp σ t) =
      (geometricDiagonal F G (h ≫ r.d.hom.hom))⁻¹ *
        TensorGaloisPoint.conjugate F K (Adeles F) G σ (r.transport t) *
        geometricDiagonal F G (h ≫ r.d.hom.hom) := by
  rw [transport_apply, transport_apply, r.adelicIso_conjugate hG hh, conjugate_comp,
    conjugate_comp]
  group

/-! ### Discrepancies and the geometric point -/

omit [NumberField F] in
/-- A discrepancy for `σ` conjugates `ψ(γ₀)` to its `σ`-conjugate. -/
theorem affineMap_geometricPoint {σ : Γ} {h : Lie.AffinePoints r.D K}
    (hh : r.IsDiscrepancy σ h) :
    Lie.affineMap G σ.toAlgHom r.geometricPoint =
      (h ≫ r.d.hom.hom) * r.geometricPoint * (h ≫ r.d.hom.hom)⁻¹ := by
  have key := hh (extendSection F r.G₀ K r.γ₀)
  have hfix : Lie.affineMap r.G₀ σ.toAlgHom (extendSection F r.G₀ K r.γ₀) =
      extendSection F r.G₀ K r.γ₀ := by
    rw [Lie.affineMap_apply]
    change _ ≫ CartesianMonoidalCategory.toUnit _ ≫ r.γ₀ =
      CartesianMonoidalCategory.toUnit _ ≫ r.γ₀
    rw [← Category.assoc]
    congr 1
    exact CartesianMonoidalCategory.toUnit_unique _ _
  rw [hfix] at key
  exact key

private theorem commute_of_conj_eq {M : Type*} [Group M] {u u' x : M}
    (h : u * x * u⁻¹ = u' * x * u'⁻¹) : u'⁻¹ * u * x = x * (u'⁻¹ * u) := by
  calc u'⁻¹ * u * x = u'⁻¹ * (u * x * u⁻¹) * u := by group
    _ = u'⁻¹ * (u' * x * u'⁻¹) * u := by rw [h]
    _ = x * (u'⁻¹ * u) := by group

/-! ### Points of the simply connected torus -/

/-- A point of the derived group over `F̄` whose image commutes with `ψ(γ₀)` has diagonal image
in the image of `transport` of a diagonal point. -/
theorem exists_transport_geometricDiagonal (hsc : IsSimplyConnected r.a.derived)
    (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup r.d)
    (hc : (r.G₀.pointCentralizer r.γ₀).IsRepresentedBy r.a.inclusion)
    (v : Lie.AffinePoints r.D K)
    (hv : (v ≫ r.d.hom.hom) * r.geometricPoint = r.geometricPoint * (v ≫ r.d.hom.hom)) :
    ∃ s : Lie.AffinePoints r.a.scTorus.toGrp K,
      r.transport (geometricDiagonal F _ s) = r.derivedImage (geometricDiagonal F r.D v) := by
  obtain ⟨w, hw⟩ := (r.commute_geometricPoint_iff_closure hc _).1 hv
  obtain ⟨s, hs⟩ := r.exists_scTorus hsc hG hd (𝟙 _) w v hw.symm
  refine ⟨s, ?_⟩
  have h1 : (geometricDiagonal F _ s ≫ (subgroupIntersectionSnd
      (r.a.covering ≫ r.a.derivedInclusion) r.a.inclusion).hom.hom) ≫
        r.a.inclusion.hom.hom =
      geometricDiagonal F r.G₀ ((s ≫ (subgroupIntersectionSnd
        (r.a.covering ≫ r.a.derivedInclusion) r.a.inclusion).hom.hom) ≫
          r.a.inclusion.hom.hom) := by
    simp only [geometricDiagonal_apply, Category.assoc]
  rw [transport_apply, h1, adelicIso_geometricDiagonal, hs, hw, derivedImage_geometricDiagonal]

/-- A point of the derived group over the geometric adeles whose image commutes with the diagonal
image of `ψ(γ₀)` lies in the image of `transport`. -/
theorem exists_transport_eq (hsc : IsSimplyConnected r.a.derived)
    (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup r.d)
    (hc : (r.G₀.pointCentralizer r.γ₀).IsRepresentedBy r.a.inclusion) (v : OverAdeles F r.D)
    (hv : r.derivedImage v * geometricDiagonal F G r.geometricPoint =
      geometricDiagonal F G r.geometricPoint * r.derivedImage v) :
    ∃ t, r.transport t = r.derivedImage v := by
  obtain ⟨w, hw⟩ := (r.commute_geometricPoint_iff hc _).1 hv
  obtain ⟨s, hs⟩ := r.exists_scTorus hsc hG hd (adelicStructure F) w v hw.symm
  exact ⟨s, by rw [transport_apply, hs, hw]⟩

/-- The image of `transport` commutes with the diagonal image of `ψ(γ₀)`. -/
theorem transport_commute (hc : (r.G₀.pointCentralizer r.γ₀).IsRepresentedBy r.a.inclusion)
    (t : OverAdeles F r.a.scTorus.toGrp) :
    r.transport t * geometricDiagonal F G r.geometricPoint =
      geometricDiagonal F G r.geometricPoint * r.transport t :=
  (r.commute_geometricPoint_iff hc _).2 ⟨_, (r.transport_apply t).symm⟩

/-! ### The cocycle -/

/-- The element `g σ(g)⁻¹ h` of the derived group over the geometric adeles. -/
def defect (g : OverAdeles F r.D) (σ : Γ) (h : Lie.AffinePoints r.D K) : OverAdeles F r.D :=
  g * (TensorGaloisPoint.conjugate F K (Adeles F) r.D σ g)⁻¹ * geometricDiagonal F r.D h

/-- `g` conjugates the image of `γA` to the diagonal image of `ψ(γ₀)`. -/
def Conjugates (γA : AdelicGroupPoints F G) (g : OverAdeles F r.D) : Prop :=
  r.derivedImage g * TensorGaloisPoint.extend F K (Adeles F) G γA * (r.derivedImage g)⁻¹ =
    geometricDiagonal F G r.geometricPoint

theorem derivedImage_defect (g : OverAdeles F r.D) (σ : Γ) (h : Lie.AffinePoints r.D K) :
    r.derivedImage (r.defect g σ h) = r.derivedImage g *
      (TensorGaloisPoint.conjugate F K (Adeles F) G σ (r.derivedImage g))⁻¹ *
        geometricDiagonal F G (h ≫ r.d.hom.hom) := by
  rw [defect, map_mul, map_mul, map_inv, derivedImage_geometricDiagonal, derivedImage_conjugate]

/-- If `g` conjugates `γA` to `ψ(γ₀)`, then the image of `g σ(g)⁻¹ h` centralizes `ψ(γ₀)`. -/
theorem defect_commute {γA : AdelicGroupPoints F G} {g : OverAdeles F r.D}
    (hg : r.Conjugates γA g) {σ : Γ} {h : Lie.AffinePoints r.D K} (hh : r.IsDiscrepancy σ h) :
    r.derivedImage (r.defect g σ h) * geometricDiagonal F G r.geometricPoint =
      geometricDiagonal F G r.geometricPoint * r.derivedImage (r.defect g σ h) := by
  have hP : TensorGaloisPoint.conjugate F K (Adeles F) G σ (r.derivedImage g) *
      TensorGaloisPoint.extend F K (Adeles F) G γA *
        (TensorGaloisPoint.conjugate F K (Adeles F) G σ (r.derivedImage g))⁻¹ =
      geometricDiagonal F G (h ≫ r.d.hom.hom) * geometricDiagonal F G r.geometricPoint *
        (geometricDiagonal F G (h ≫ r.d.hom.hom))⁻¹ := by
    have := congrArg (TensorGaloisPoint.conjugate F K (Adeles F) G σ) hg
    rw [map_mul, map_mul, map_inv, TensorGaloisPoint.conjugate_extend,
      conjugate_geometricDiagonal, r.affineMap_geometricPoint hh, map_mul, map_mul,
      map_inv] at this
    exact this
  have hU : geometricDiagonal F G (h ≫ r.d.hom.hom) * geometricDiagonal F G r.geometricPoint =
      TensorGaloisPoint.conjugate F K (Adeles F) G σ (r.derivedImage g) *
        TensorGaloisPoint.extend F K (Adeles F) G γA *
        (TensorGaloisPoint.conjugate F K (Adeles F) G σ (r.derivedImage g))⁻¹ *
        geometricDiagonal F G (h ≫ r.d.hom.hom) := by
    rw [hP]; group
  rw [derivedImage_defect, mul_assoc _ (geometricDiagonal F G (h ≫ r.d.hom.hom)), hU]
  conv_rhs => rw [← hg]
  group

/-- The cocycle identity, up to diagonal points of the simply connected torus. -/
theorem exists_geometricDiagonal_cocycle (hsc : IsSimplyConnected r.a.derived)
    (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup r.d)
    (hc : (r.G₀.pointCentralizer r.γ₀).IsRepresentedBy r.a.inclusion)
    {g : OverAdeles F r.D} {σ τ : Γ} {hσ hτ hστ : Lie.AffinePoints r.D K}
    (hhσ : r.IsDiscrepancy σ hσ) (hhτ : r.IsDiscrepancy τ hτ)
    (hhστ : r.IsDiscrepancy (σ * τ) hστ) {tσ tτ tστ : OverAdeles F r.a.scTorus.toGrp}
    (htσ : r.transport tσ = r.derivedImage (r.defect g σ hσ))
    (htτ : r.transport tτ = r.derivedImage (r.defect g τ hτ))
    (htστ : r.transport tστ = r.derivedImage (r.defect g (σ * τ) hστ)) :
    ∃ s : Lie.AffinePoints r.a.scTorus.toGrp K, geometricDiagonal F _ s =
      tστ⁻¹ * (tσ * TensorGaloisPoint.conjugate F K (Adeles F) r.a.scTorus.toGrp σ tτ) := by
  let v := hστ⁻¹ * Lie.affineMap r.D σ.toAlgHom hτ * hσ
  have hv : (v ≫ r.d.hom.hom) * r.geometricPoint = r.geometricPoint * (v ≫ r.d.hom.hom) := by
    have hmul : Lie.affineMap G (σ * τ).toAlgHom r.geometricPoint =
        Lie.affineMap G σ.toAlgHom (Lie.affineMap G τ.toAlgHom r.geometricPoint) :=
      Lie.affineMap_comp G τ.toAlgHom σ.toAlgHom _
    rw [r.affineMap_geometricPoint hhστ, r.affineMap_geometricPoint hhτ, map_mul, map_mul,
      map_inv, r.affineMap_geometricPoint hhσ] at hmul
    have hdv : v ≫ r.d.hom.hom = (hστ ≫ r.d.hom.hom)⁻¹ *
        (Lie.affineMap G σ.toAlgHom (hτ ≫ r.d.hom.hom) * (hσ ≫ r.d.hom.hom)) := by
      rw [← affinePointsTarget_apply r.D r.d (CommAlgCat.of F K)]
      simp only [v, map_mul, map_inv, affinePointsTarget_apply, Lie.affineMap_apply,
        Category.assoc, mul_assoc]
    rw [hdv]
    refine commute_of_conj_eq ?_
    rw [hmul]
    group
  obtain ⟨s, hs⟩ := r.exists_transport_geometricDiagonal hsc hG hd hc v hv
  refine ⟨s, r.transport_injective hsc ?_⟩
  have key : geometricDiagonal F r.D v = (r.defect g (σ * τ) hστ)⁻¹ * (r.defect g σ hσ *
      ((geometricDiagonal F r.D hσ)⁻¹ *
        TensorGaloisPoint.conjugate F K (Adeles F) r.D σ (r.defect g τ hτ) *
          geometricDiagonal F r.D hσ)) := by
    simp only [v, defect, map_mul, map_inv, TensorGaloisPoint.conjugate_mul,
      conjugate_geometricDiagonal]
    group
  rw [hs, key, map_mul r.transport, map_mul r.transport, map_inv r.transport, htστ, htσ,
    r.transport_conjugate hG hhσ, htτ]
  simp only [map_mul, map_inv, derivedImage_geometricDiagonal, derivedImage_conjugate]

/-- Two conjugating elements give cohomologous cocycles, up to diagonal points of the simply
connected torus. -/
theorem exists_geometricDiagonal_coboundary (hsc : IsSimplyConnected r.a.derived)
    (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup r.d)
    (hc : (r.G₀.pointCentralizer r.γ₀).IsRepresentedBy r.a.inclusion)
    {g g' : OverAdeles F r.D} {σ : Γ} {h h' : Lie.AffinePoints r.D K}
    (hh : r.IsDiscrepancy σ h) (hh' : r.IsDiscrepancy σ h')
    {s t t' : OverAdeles F r.a.scTorus.toGrp}
    (hs : r.transport s = r.derivedImage (g' * g⁻¹))
    (ht : r.transport t = r.derivedImage (r.defect g σ h))
    (ht' : r.transport t' = r.derivedImage (r.defect g' σ h')) :
    ∃ c : Lie.AffinePoints r.a.scTorus.toGrp K, geometricDiagonal F _ c =
      t'⁻¹ * (s * t * (TensorGaloisPoint.conjugate F K (Adeles F) r.a.scTorus.toGrp σ s)⁻¹) := by
  let v := h'⁻¹ * h
  have hv : (v ≫ r.d.hom.hom) * r.geometricPoint = r.geometricPoint * (v ≫ r.d.hom.hom) := by
    have hdv : v ≫ r.d.hom.hom = (h' ≫ r.d.hom.hom)⁻¹ * (h ≫ r.d.hom.hom) := by
      rw [← affinePointsTarget_apply r.D r.d (CommAlgCat.of F K)]
      simp only [v, map_mul, map_inv, affinePointsTarget_apply]
    rw [hdv]
    refine commute_of_conj_eq ?_
    rw [← r.affineMap_geometricPoint hh, ← r.affineMap_geometricPoint hh']
  obtain ⟨c, hc'⟩ := r.exists_transport_geometricDiagonal hsc hG hd hc v hv
  refine ⟨c, r.transport_injective hsc ?_⟩
  have key : geometricDiagonal F r.D v = (r.defect g' σ h')⁻¹ * (g' * g⁻¹ * r.defect g σ h *
      ((geometricDiagonal F r.D h)⁻¹ *
        TensorGaloisPoint.conjugate F K (Adeles F) r.D σ (g' * g⁻¹) *
          geometricDiagonal F r.D h)⁻¹) := by
    simp only [v, defect, map_mul, map_inv]
    group
  rw [hc', key, map_mul r.transport, map_mul r.transport, map_mul r.transport,
    map_inv r.transport, map_inv r.transport, ht', hs, ht, r.transport_conjugate hG hh, hs]
  simp only [map_mul, map_inv, derivedImage_geometricDiagonal, derivedImage_conjugate]

end Langlands.Stabilization.Elliptic.RegularDatum
