import Langlands.Stabilization.Elliptic.FirstObstructionClass
import Langlands.Stabilization.Elliptic.FirstObstructionHasse

/-! # A trivial first obstruction class gives a rational point in the derived adelic orbit -/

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

/-- The image under `transport` of a diagonal point of the simply connected torus is the image of
a diagonal point of the derived group. -/
theorem exists_transport_geometricDiagonal_eq (hG : IsConnectedReductive G)
    (hd : IsDerivedSubgroup r.d) (m : Lie.AffinePoints r.a.scTorus.toGrp K) :
    ∃ v : Lie.AffinePoints r.D K,
      r.transport (geometricDiagonal F _ m) = r.derivedImage (geometricDiagonal F r.D v) := by
  obtain ⟨v, hv⟩ := r.exists_derived_of_scTorus hG hd (𝟙 _) m
  refine ⟨v, ?_⟩
  have h1 : (geometricDiagonal F _ m ≫ (subgroupIntersectionSnd
      (r.a.covering ≫ r.a.derivedInclusion) r.a.inclusion).hom.hom) ≫
        r.a.inclusion.hom.hom =
      geometricDiagonal F r.G₀ ((m ≫ (subgroupIntersectionSnd
        (r.a.covering ≫ r.a.derivedInclusion) r.a.inclusion).hom.hom) ≫
          r.a.inclusion.hom.hom) := by
    simp only [geometricDiagonal_apply, Category.assoc]
  rw [transport_apply, h1, adelicIso_geometricDiagonal, ← hv, derivedImage_geometricDiagonal]

/-- Every point of the simply connected torus over the geometric adeles has `transport` image in
the image of the derived group. -/
theorem exists_derivedImage_eq_transport (hG : IsConnectedReductive G)
    (hd : IsDerivedSubgroup r.d) (s : OverAdeles F r.a.scTorus.toGrp) :
    ∃ u : OverAdeles F r.D, r.derivedImage u = r.transport s := by
  obtain ⟨u, hu⟩ := r.exists_derived_of_scTorus hG hd (adelicStructure F) s
  exact ⟨u, by rw [derivedImage_apply, hu, transport_apply]; rfl⟩

/-- Extension of scalars from `𝔸` to `F̄ ⊗ 𝔸` commutes with the map of the derived group. -/
theorem extend_affinePointsTarget (a : AdelicGroupPoints F r.D) :
    TensorGaloisPoint.extend F K (Adeles F) G
        (r.D.affinePointsTarget r.d (CommAlgCat.of F (Adeles F)) a) =
      r.derivedImage (TensorGaloisPoint.extend F K (Adeles F) r.D a) := by
  rw [derivedImage_apply, TensorGaloisPoint.extend, TensorGaloisPoint.extend, Lie.affineMap_apply,
    Lie.affineMap_apply, affinePointsTarget_apply, Category.assoc]

/-- If the first class is trivial, the coboundaries of a suitable conjugating element are diagonal.
Here `s` trivializes the class modulo the diagonal. -/
theorem defect_mem_range_of_coboundary (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup r.d)
    {g : OverAdeles F r.D} {σ : Γ} {h : Lie.AffinePoints r.D K} (hh : r.IsDiscrepancy σ h)
    {s t : OverAdeles F r.a.scTorus.toGrp} (ht : r.transport t = r.derivedImage (r.defect g σ h))
    (hst : s⁻¹ * t * TensorGaloisPoint.conjugate F K (Adeles F) r.a.scTorus.toGrp σ s ∈
      (geometricDiagonal F r.a.scTorus.toGrp).range)
    {u : OverAdeles F r.D} (hu : r.derivedImage u = r.transport s) :
    (u⁻¹ * g) * (TensorGaloisPoint.conjugate F K (Adeles F) r.D σ (u⁻¹ * g))⁻¹ ∈
      (geometricDiagonal F r.D).range := by
  obtain ⟨m, hm⟩ := hst
  obtain ⟨v, hv⟩ := r.exists_transport_geometricDiagonal_eq hG hd m
  have key : r.derivedImage (r.defect (u⁻¹ * g) σ h) =
      r.transport (s⁻¹ * t * TensorGaloisPoint.conjugate F K (Adeles F) r.a.scTorus.toGrp σ s) := by
    rw [map_mul, map_mul, map_inv, r.transport_conjugate hG hh, ht, derivedImage_defect,
      derivedImage_defect, ← hu]
    simp only [map_mul, map_inv]
    group
  rw [← hm, hv] at key
  have hdef := r.derivedImage_injective hd key
  have hvh : geometricDiagonal F r.D (v * h⁻¹) =
      r.defect (u⁻¹ * g) σ h * (geometricDiagonal F r.D h)⁻¹ := by
    rw [map_mul, map_inv, ← hdef]
  exact ⟨v * h⁻¹, by rw [hvh, defect, mul_inv_cancel_right]⟩

/-- **Vanishing of the first class.** If the first obstruction class of `γA` is trivial, a point
of the derived group over `𝔸` conjugates `γA` to a rational point. -/
theorem meetsByDerived_of_hasFirstClass_one (hr : r.IsRegularElliptic)
    (γA : AdelicGroupPoints F G) (h1 : r.HasFirstClass γA 1) : r.MeetsByDerived γA := by
  obtain ⟨-, hG, -, hd, hDsc, hc, -, -⟩ := hr
  obtain ⟨g, z, hz, hg, hz1, hσ⟩ := h1
  -- A trivialization of the class.
  have hz1' : Quotient.mk (TwistedConjugacy.cohomologySetoid Γ (TorusAdeleQuotient F r.a.scTorus))
      z = TwistedConjugacy.neutral Γ (TorusAdeleQuotient F r.a.scTorus) :=
    congrArg Subtype.val hz1
  rw [TwistedConjugacy.neutral, Quotient.eq] at hz1'
  obtain ⟨b, hb⟩ := hz1'
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective
    (geometricDiagonal F r.a.scTorus.toGrp).range b
  obtain ⟨u, hu⟩ := r.exists_derivedImage_eq_transport hG hd s
  -- The new conjugating element.
  have hg₁ : r.Conjugates γA (u⁻¹ * g) := by
    have hcomm := r.transport_commute hc s
    unfold Conjugates
    rw [map_mul, map_inv, hu]
    calc _ = (r.transport s)⁻¹ * (r.derivedImage g * TensorGaloisPoint.extend F K (Adeles F) G γA *
          (r.derivedImage g)⁻¹) * r.transport s := by group
      _ = _ := by rw [hg, mul_assoc, ← hcomm, inv_mul_cancel_left]
  have hdiag : ∀ σ : Γ, (u⁻¹ * g) *
      (TensorGaloisPoint.conjugate F K (Adeles F) r.D σ (u⁻¹ * g))⁻¹ ∈
        (geometricDiagonal F r.D).range := by
    intro σ
    obtain ⟨h, t, hh, ht, htz⟩ := hσ σ
    refine r.defect_mem_range_of_coboundary hG hd hh ht ?_ hu
    have hbσ := hb σ
    change 1 = (QuotientGroup.mk' _ s)⁻¹ * z.val σ *
      QuotientGroup.mk' _ (TensorGaloisPoint.conjugate F K (Adeles F) r.a.scTorus.toGrp σ s)
      at hbσ
    have key : QuotientGroup.mk' (geometricDiagonal F r.a.scTorus.toGrp).range
        (s⁻¹ * t * TensorGaloisPoint.conjugate F K (Adeles F) r.a.scTorus.toGrp σ s) = 1 := by
      rw [map_mul, map_mul, map_inv, htz]
      exact hbσ.symm
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at key
  -- The Hasse principle and descent.
  obtain ⟨c, a, hca⟩ := exists_geometricDiagonal_mul_extend F r.D hDsc _ hdiag
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let w := r.D.affinePointsTarget r.d (CommAlgCat.of F (Adeles F)) a
  have hx : TensorGaloisPoint.extend F K (Adeles F) G (w * γA * w⁻¹) ∈
      (geometricDiagonal F G).range := by
    have hext : r.derivedImage (TensorGaloisPoint.extend F K (Adeles F) r.D a) =
        (geometricDiagonal F G (c ≫ r.d.hom.hom))⁻¹ * r.derivedImage (u⁻¹ * g) := by
      rw [hca, map_mul, derivedImage_geometricDiagonal, inv_mul_cancel_left]
    have hw : TensorGaloisPoint.extend F K (Adeles F) G w =
        (geometricDiagonal F G (c ≫ r.d.hom.hom))⁻¹ * r.derivedImage (u⁻¹ * g) :=
      (r.extend_affinePointsTarget a).trans hext
    unfold Conjugates at hg₁
    refine ⟨(c ≫ r.d.hom.hom)⁻¹ * r.geometricPoint * (c ≫ r.d.hom.hom), ?_⟩
    simp only [map_mul, map_inv]
    rw [hw, ← hg₁]
    group
  obtain ⟨x, hx'⟩ := exists_extendSection_of_extend_mem_range F G _ hx
  exact ⟨a, x, hx'.symm⟩

end Langlands.Stabilization.Elliptic.RegularDatum
