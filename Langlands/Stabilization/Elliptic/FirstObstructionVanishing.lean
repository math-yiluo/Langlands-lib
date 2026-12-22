import Langlands.Stabilization.Elliptic.FirstObstructionClass
import Langlands.GroupScheme.GeometricConjugacyInjection
import Mathlib.RingTheory.Flat.Basic

/-! # A rational point in the derived adelic orbit gives the trivial first obstruction -/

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

omit [NumberField F] in
/-- Extension of coefficients of a rational point is the rational point over the new
coefficients. -/
theorem affineMap_extendSection (H : GroupScheme (Spec (CommRingCat.of F))) {A A' : Type}
    [CommRing A] [Algebra F A] [CommRing A'] [Algebra F A'] (f : A →ₐ[F] A')
    (x : SectionPoints F H) :
    Lie.affineMap H f (extendSection F H A x) = extendSection F H A' x := by
  rw [Lie.affineMap_apply]
  change _ ≫ CartesianMonoidalCategory.toUnit _ ≫ x = CartesianMonoidalCategory.toUnit _ ≫ x
  rw [← Category.assoc]
  congr 1
  exact CartesianMonoidalCategory.toUnit_unique _ _

omit [NumberField F] in
/-- Extension of coefficients of a rational point, for `affinePointMap`. -/
theorem affinePointMap_extendSection (H : GroupScheme (Spec (CommRingCat.of F))) {A A' : Type}
    [CommRing A] [Algebra F A] [CommRing A'] [Algebra F A'] (f : A →ₐ[F] A')
    (x : SectionPoints F H) :
    H.affinePointMap (CommAlgCat.ofHom f) (extendSection F H A x) = extendSection F H A' x := by
  rw [affinePointMap_apply]
  change _ ≫ CartesianMonoidalCategory.toUnit _ ≫ x = CartesianMonoidalCategory.toUnit _ ≫ x
  rw [← Category.assoc]
  congr 1
  exact CartesianMonoidalCategory.toUnit_unique _ _

theorem derivedImage_extend (a : AdelicGroupPoints F r.D) :
    r.derivedImage (TensorGaloisPoint.extend F K (Adeles F) r.D a) =
      TensorGaloisPoint.extend F K (Adeles F) G
        (r.D.affinePointsTarget r.d (CommAlgCat.of F (Adeles F)) a) := by
  simp only [derivedImage_apply, TensorGaloisPoint.extend, Lie.affineMap_apply,
    affinePointsTarget_apply, Category.assoc]

/-- A rational point conjugate in `G(𝔸)` to a point `γA` whose class over `𝔸 ⊗ F̄` is that of
`ψ(γ₀)` is conjugate to `ψ(γ₀)` in `G(F̄)`. -/
theorem isConj_extendSection_geometricPoint [LocallyOfFiniteType G.X.hom]
    (γA : AdelicGroupPoints F G)
    (hγ : fromAdeles F G (ConjClasses.mk γA) = fromClosure F G r.geometricClass)
    (x : SectionPoints F G) (hx : IsConj γA (extendSection F G (Adeles F) x)) :
    IsConj (extendSection F G K x) r.geometricPoint := by
  have : Nontrivial (GeometricAdeles F) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right
      F (Adeles F) (AlgebraicClosure F)
      (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F)
  have hinj : Function.Injective (fromClosure F G) :=
    conjClassesMap_injective_of_isAlgClosed F G (AlgebraicClosure F)
      (CommAlgCat.of F (GeometricAdeles F)) (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
  rw [← ConjClasses.mk_eq_mk_iff_isConj]
  apply hinj
  change _ = fromClosure F G r.geometricClass
  rw [← hγ, ConjClasses.mk_eq_mk_iff_isConj.2 hx]
  change ConjClasses.mk (G.affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeRight : K →ₐ[F] GeometricAdeles F))
        (extendSection F G K x)) =
    ConjClasses.mk (G.affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F))
        (extendSection F G (Adeles F) x))
  rw [affinePointMap_extendSection, affinePointMap_extendSection]

/-- A point of `G(F̄)` conjugate to `ψ(γ₀)` is conjugated to `ψ(γ₀)` by the image of a point of
the derived group. -/
theorem exists_derived_conj (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup r.d)
    (hc : (r.G₀.pointCentralizer r.γ₀).IsRepresentedBy r.a.inclusion)
    {y : Lie.AffinePoints G K} (hy : IsConj y r.geometricPoint) :
    ∃ k : Lie.AffinePoints r.D K,
      (k ≫ r.d.hom.hom) * y * (k ≫ r.d.hom.hom)⁻¹ = r.geometricPoint := by
  obtain ⟨c, hc'⟩ := isConj_iff.1 hy
  obtain ⟨t, w, htw⟩ := r.exists_torus_mul_derived (𝟙 _) ((r.ψ.toFun (𝟙 _)).symm c)
  obtain ⟨k, hk⟩ :=
    (r.exists_derived_iff hG hd (𝟙 _) (w ≫ r.a.derivedInclusion.hom.hom)).1 ⟨w, rfl⟩
  refine ⟨k, ?_⟩
  have hW := (r.commute_geometricPoint_iff_closure hc
    (r.ψ.toFun (𝟙 _) (t ≫ r.a.inclusion.hom.hom))).2 ⟨t, rfl⟩
  have hsplit : k ≫ r.d.hom.hom = (r.ψ.toFun (𝟙 _) (t ≫ r.a.inclusion.hom.hom))⁻¹ * c := by
    have : c = r.ψ.toFun (𝟙 _) (t ≫ r.a.inclusion.hom.hom) *
        r.ψ.toFun (𝟙 _) (w ≫ r.a.derivedInclusion.hom.hom) := by
      rw [← map_mul, htw, MulEquiv.apply_symm_apply]
    rw [hk, this, inv_mul_cancel_left]
  rw [hsplit]
  calc _ = (r.ψ.toFun (𝟙 _) (t ≫ r.a.inclusion.hom.hom))⁻¹ * (c * y * c⁻¹) *
        r.ψ.toFun (𝟙 _) (t ≫ r.a.inclusion.hom.hom) := by group
    _ = _ := by rw [hc', mul_assoc, ← hW, inv_mul_cancel_left]

/-- If the adelic orbit of `γA` under the derived group meets the rational points, the first
obstruction class of `γA` is trivial (Kottwitz 1986, §6.3). -/
theorem hasFirstClass_one_of_meetsByDerived (hr : r.IsRegularElliptic)
    (γA : AdelicGroupPoints F G)
    (hγ : fromAdeles F G (ConjClasses.mk γA) = fromClosure F G r.geometricClass)
    (hm : r.MeetsByDerived γA) : r.HasFirstClass γA 1 := by
  obtain ⟨-, hG, hsc, hd, -, hc, -, hdisc⟩ := hr
  obtain ⟨a, x, hx⟩ := hm
  have hx : r.D.affinePointsTarget r.d (CommAlgCat.of F (Adeles F)) a * γA *
      (r.D.affinePointsTarget r.d (CommAlgCat.of F (Adeles F)) a)⁻¹ =
        extendSection F G (Adeles F) x := hx
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨k, hk⟩ := r.exists_derived_conj hG hd hc
    (r.isConj_extendSection_geometricPoint γA hγ x (isConj_iff.2 ⟨_, hx⟩))
  let g : OverAdeles F r.D :=
    geometricDiagonal F r.D k * TensorGaloisPoint.extend F K (Adeles F) r.D a
  have hext : TensorGaloisPoint.extend F K (Adeles F) G (extendSection F G (Adeles F) x) =
      geometricDiagonal F G (extendSection F G K x) := by
    rw [geometricDiagonal_extendSection]
    exact affineMap_extendSection G _ x
  have hg : r.Conjugates γA g := by
    have hx' := congrArg (TensorGaloisPoint.extend F K (Adeles F) G) hx
    rw [map_mul, map_mul, map_inv, hext] at hx'
    have hk' := congrArg (geometricDiagonal F G) hk
    rw [map_mul, map_mul, map_inv] at hk'
    unfold Conjugates
    rw [map_mul, derivedImage_geometricDiagonal, derivedImage_extend]
    calc _ = geometricDiagonal F G (k ≫ r.d.hom.hom) *
          (TensorGaloisPoint.extend F K (Adeles F) G
            (r.D.affinePointsTarget r.d (CommAlgCat.of F (Adeles F)) a) *
          TensorGaloisPoint.extend F K (Adeles F) G γA *
          (TensorGaloisPoint.extend F K (Adeles F) G
            (r.D.affinePointsTarget r.d (CommAlgCat.of F (Adeles F)) a))⁻¹) *
          (geometricDiagonal F G (k ≫ r.d.hom.hom))⁻¹ := by group
      _ = _ := by rw [hx', hk']
  choose h hh using hdisc
  have hdef : ∀ σ : Γ, ∃ t : OverAdeles F r.a.scTorus.toGrp,
      r.transport t = r.derivedImage (r.defect g σ (h σ)) ∧
        QuotientGroup.mk' (geometricDiagonal F r.a.scTorus.toGrp).range t = 1 := by
    intro σ
    let v := k * (Lie.affineMap r.D σ.toAlgHom k)⁻¹ * h σ
    have hdefect : r.defect g σ (h σ) = geometricDiagonal F r.D v := by
      simp only [defect, g, v, map_mul, map_inv, TensorGaloisPoint.conjugate_extend,
        conjugate_geometricDiagonal]
      group
    have hdv : v ≫ r.d.hom.hom = (k ≫ r.d.hom.hom) *
        (Lie.affineMap G σ.toAlgHom (k ≫ r.d.hom.hom))⁻¹ * (h σ ≫ r.d.hom.hom) := by
      rw [← affinePointsTarget_apply r.D r.d (CommAlgCat.of F K)]
      simp only [v, map_mul, map_inv, affinePointsTarget_apply, Lie.affineMap_apply,
        Category.assoc]
    have hσP := r.affineMap_geometricPoint (hh σ)
    have hkσ := congrArg (Lie.affineMap G σ.toAlgHom) hk
    rw [map_mul, map_mul, map_inv, affineMap_extendSection] at hkσ
    have hconj : (v ≫ r.d.hom.hom) * r.geometricPoint * (v ≫ r.d.hom.hom)⁻¹ =
        r.geometricPoint := by
      calc _ = (k ≫ r.d.hom.hom) * (Lie.affineMap G σ.toAlgHom (k ≫ r.d.hom.hom))⁻¹ *
            ((h σ ≫ r.d.hom.hom) * r.geometricPoint * (h σ ≫ r.d.hom.hom)⁻¹) *
            Lie.affineMap G σ.toAlgHom (k ≫ r.d.hom.hom) * (k ≫ r.d.hom.hom)⁻¹ := by
            rw [hdv]; group
        _ = (k ≫ r.d.hom.hom) * (Lie.affineMap G σ.toAlgHom (k ≫ r.d.hom.hom))⁻¹ *
            (Lie.affineMap G σ.toAlgHom (k ≫ r.d.hom.hom) * extendSection F G K x *
              (Lie.affineMap G σ.toAlgHom (k ≫ r.d.hom.hom))⁻¹) *
            Lie.affineMap G σ.toAlgHom (k ≫ r.d.hom.hom) * (k ≫ r.d.hom.hom)⁻¹ := by
            rw [← hσP, ← hkσ]
        _ = (k ≫ r.d.hom.hom) * extendSection F G K x * (k ≫ r.d.hom.hom)⁻¹ := by group
        _ = _ := hk
    have hv : (v ≫ r.d.hom.hom) * r.geometricPoint = r.geometricPoint * (v ≫ r.d.hom.hom) := by
      calc _ = ((v ≫ r.d.hom.hom) * r.geometricPoint * (v ≫ r.d.hom.hom)⁻¹) *
            (v ≫ r.d.hom.hom) := by group
        _ = _ := by rw [hconj]
    obtain ⟨s, hs⟩ := r.exists_transport_geometricDiagonal hsc hG hd hc v hv
    exact ⟨geometricDiagonal F _ s, by rw [hs, hdefect],
      (QuotientGroup.eq_one_iff _).2 ⟨s, rfl⟩⟩
  choose t ht ht1 using hdef
  let z : TwistedConjugacy.Cocycle Γ (TorusAdeleQuotient F r.a.scTorus) :=
    ⟨fun _ => 1, fun σ τ => by simp⟩
  exact ⟨g, z, IsLocallyConstant.const 1, hg, rfl, fun σ => ⟨h σ, t σ, hh σ, ht σ, ht1 σ⟩⟩

end Langlands.Stabilization.Elliptic.RegularDatum
