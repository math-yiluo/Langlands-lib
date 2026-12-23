import Langlands.Global.TorusInfiniteDensity
import Langlands.Global.WeilRestrictionRealPointsContinuity
import Langlands.GroupScheme.Torus.Geometry

/-! # Density at the archimedean places from the case of `ℚ` -/

noncomputable section

namespace Langlands.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.NumberField Langlands.GroupScheme
open scoped _root_.CategoryTheory.MonObj _root_.TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace TorusInfiniteDensityReduction

variable (F : Type) [Field F] [NumberField F]

/-- Algebra maps over `F` out of `F ⊗[ℚ] ℚ` are unique. -/
theorem tensorRat_algHom_ext {A : Type} [CommRing A] [Algebra F A]
    (f g : F ⊗[ℚ] ℚ →ₐ[F] A) : f = g := by
  let e := Algebra.TensorProduct.rid ℚ F F
  have h : f.comp e.symm.toAlgHom = g.comp e.symm.toAlgHom :=
    AlgHom.ext fun x => ((f.comp _).commutes x).trans ((g.comp _).commutes x).symm
  apply AlgHom.ext
  intro z
  have hz := congrArg (fun φ : F →ₐ[F] A => φ (e z)) h
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using hz

/-- Two successive coefficient changes are one change along the composite. -/
theorem affinePointMap_affinePointMap {R : CommRingCat.{0}} (H : GroupScheme (Spec R))
    {A B C : CommAlgCat.{0} R} (f : A ⟶ B) (g : B ⟶ C) (x : H.affinePoints A) :
    H.affinePointMap g (H.affinePointMap f x) = H.affinePointMap (f ≫ g) x := by
  rw [GroupScheme.affinePointMap_comp]
  rfl

end TorusInfiniteDensityReduction

open TorusInfiniteDensityReduction in
/-- **Reduction to `ℚ`.** If the Weil restriction to `ℚ` of every affine torus over a number
field is a torus, then rational points of tori are dense at the archimedean places. -/
theorem torusInfiniteDensity_of_weilRestriction
    (hW : ∀ (F : Type) [Field F] [NumberField F] (T : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom],
      IsTorus T → IsTorus (AffineWeil.groupScheme ℚ F T)) :
    TorusInfiniteDensityStatement := by
  intro F _ _ T _ hT
  let : Smooth T.X.hom := hT.smooth
  let W := AffineWeil.groupScheme ℚ F T
  have hd := AdelicGroupPoints.denseRange_infinite_rational_of_isTorus W (hW F T hT)
  let a := RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv
  let a₁ : CommAlgCat.of (CommRingCat.of ℚ) ℝ ⟶
      CommAlgCat.of (CommRingCat.of ℚ) (InfiniteAdeleRing ℚ) :=
    CommAlgCat.ofHom a.toAlgEquiv.toAlgHom
  let a₂ : CommAlgCat.of (CommRingCat.of ℚ) (InfiniteAdeleRing ℚ) ⟶
      CommAlgCat.of (CommRingCat.of ℚ) ℝ :=
    CommAlgCat.ofHom a.symm.toAlgEquiv.toAlgHom
  let Ψ : InfiniteAdelicGroupPoints ℚ W → InfiniteAdelicGroupPoints F T :=
    fun x => AdelicWeilRestriction.realPointsEquiv F T (W.affinePointMap a₂ x)
  have hΨc : Continuous Ψ :=
    (AdelicWeilRestriction.continuous_realPointsEquiv F T).comp
      (W.continuous_affinePointMap a₂ a.symm.continuous)
  have hΨs : Function.Surjective Ψ := by
    intro y
    obtain ⟨x, rfl⟩ := (AdelicWeilRestriction.realPointsEquiv F T).surjective y
    refine ⟨W.affinePointMap a₁ x, ?_⟩
    have h₁₂ : a₁ ≫ a₂ = 𝟙 _ := by
      ext r
      exact a.symm_apply_apply r
    change AdelicWeilRestriction.realPointsEquiv F T (W.affinePointMap a₂ (W.affinePointMap a₁ x)) = _
    rw [← MonoidHom.comp_apply, ← W.affinePointMap_comp, h₁₂, W.affinePointMap_id]
    rfl
  refine (hΨs.denseRange.comp hd hΨc).mono ?_
  rintro _ ⟨d, rfl⟩
  let x := AffineWeil.pointsEquiv ℚ F T ℚ d
  refine ⟨T.affinePointMap (CommAlgCat.ofHom (Algebra.TensorProduct.rid ℚ F F).toAlgHom) x, ?_⟩
  -- the rational point of `T` and the image of the rational point of `W`
  let πF : AdeleRing (RingOfIntegers F) F →ₐ[F] InfiniteAdeleRing F :=
    AlgHom.fst F (InfiniteAdeleRing F) (FiniteAdeles F)
  let πℚ : AdeleRing (RingOfIntegers ℚ) ℚ →ₐ[ℚ] InfiniteAdeleRing ℚ :=
    AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeles ℚ)
  have hℚ : CommAlgCat.ofHom (Algebra.ofId ℚ (AdeleRing (RingOfIntegers ℚ) ℚ)) ≫
      CommAlgCat.ofHom πℚ ≫ a₂ = CommAlgCat.ofHom (Algebra.ofId ℚ ℝ) := by
    apply CommAlgCat.hom_ext
    exact AlgHom.ext fun q => (AlgHom.commutes _ q).trans (AlgHom.commutes _ q).symm
  have hF : CommAlgCat.ofHom (Algebra.TensorProduct.rid ℚ F F).toAlgHom ≫
      CommAlgCat.ofHom (Algebra.ofId F (AdeleRing (RingOfIntegers F) F)) ≫ CommAlgCat.ofHom πF =
      CommAlgCat.ofHom (Algebra.TensorProduct.lTensor (S := F) F (Algebra.ofId ℚ ℝ)) ≫
        CommAlgCat.ofHom (AdelicWeilRestriction.realTensorEquiv F).toAlgHom := by
    apply CommAlgCat.hom_ext
    exact tensorRat_algHom_ext F _ _
  change T.affinePointMap (CommAlgCat.ofHom πF)
      (T.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F (AdeleRing (RingOfIntegers F) F)))
        (T.affinePointMap (CommAlgCat.ofHom (Algebra.TensorProduct.rid ℚ F F).toAlgHom) x)) =
    AdelicWeilRestriction.realPointsEquiv F T (W.affinePointMap a₂
      (W.affinePointMap (CommAlgCat.ofHom πℚ)
        (W.affinePointMap
          (CommAlgCat.ofHom (Algebra.ofId ℚ (AdeleRing (RingOfIntegers ℚ) ℚ))) d)))
  rw [affinePointMap_affinePointMap, affinePointMap_affinePointMap,
    affinePointMap_affinePointMap, affinePointMap_affinePointMap, hℚ, hF,
    AdelicWeilRestriction.realPointsEquiv_apply, AffineWeil.pointsEquiv_naturality,
    affinePointMap_affinePointMap]

end Langlands.Global
