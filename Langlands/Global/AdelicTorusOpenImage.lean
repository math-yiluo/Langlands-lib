import Langlands.Global.AdelicOpenImage
import Langlands.GroupScheme.AffinePointRingPointComparison
import Langlands.GroupScheme.Torus.RealTorusApproximation
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints

/-! # Rational cosets of open adelic images in tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

section InfiniteMap

variable (F : Type u) [Field F] [NumberField F]
  (G H : GroupScheme (Spec (CommRingCat.of F))) (f : G ⟶ H)

/-- The continuous homomorphism on the archimedean factors of the adelic groups. -/
def infiniteMap : InfiniteAdelicGroupPoints F G →ₜ* InfiniteAdelicGroupPoints F H where
  toMonoidHom := G.affinePointsTarget f (CommAlgCat.of F (InfiniteAdeleRing F))
  continuous_toFun := G.continuous_affinePointsTarget _ f

variable [IsAffine G.X.left] [IsAffine H.X.left]

/-- An adelic homomorphism that is open induces an open map at infinity. -/
theorem isOpenMap_infiniteMap (hopen : IsOpenMap (map F G H f)) :
    IsOpenMap (infiniteMap F G H f) := by
  intro S hS
  have hproj : IsOpenMap (infinite F H) :=
    isOpenMap_fst.comp (split F H).toHomeomorph.isOpenMap
  have h := hproj _ (hopen _ (hS.preimage (infinite F G).continuous))
  have he :
      infinite F H '' (map F G H f '' (infinite F G ⁻¹' S)) = infiniteMap F G H f '' S := by
    rw [← Set.image_comp]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨infinite F G x, hx, (infinite_map' f x).symm⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨ofInfinite F G y, ?_, ?_⟩
      · change infinite F G (ofInfinite F G y) ∈ S
        rwa [infinite_ofInfinite]
      · exact (infinite_map' f _).trans (congrArg (infiniteMap F G H f)
          (infinite_ofInfinite F G y))
  exact he ▸ h

end InfiniteMap

section Torus

variable (T : GroupScheme (Spec (CommRingCat.of ℚ))) [IsAffine T.X.left]

/-- At the unique infinite place of `ℚ`, actual rational points of a torus
are dense in its actual infinite adelic points. -/
theorem denseRange_infinite_rational_of_isTorus (hT : IsTorus T) :
    DenseRange (fun d : RationalGroupPoints ℚ T => infinite ℚ T (rational ℚ T d)) := by
  let C := CommAlgCat.of ℚ ℝ
  let A := CommAlgCat.of ℚ (InfiniteAdeleRing ℚ)
  let : TopologicalSpace C := inferInstanceAs (TopologicalSpace ℝ)
  let : TopologicalSpace A := inferInstanceAs (TopologicalSpace (InfiniteAdeleRing ℚ))
  let : TopologicalSpace (T.affinePoints C) := T.affinePointsTopologicalSpace C
  let a := RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv
  let a₁ : C ⟶ A := CommAlgCat.ofHom a.toAlgEquiv.toAlgHom
  let a₂ : A ⟶ C := CommAlgCat.ofHom a.symm.toAlgEquiv.toAlgHom
  let e := T.affinePointsRingPointHomeomorph C
  let g : RingPoint ℚ T.X ℝ → InfiniteAdelicGroupPoints ℚ T :=
    T.affinePointMap a₁ ∘ e.symm
  have hₐ : a₂ ≫ a₁ = 𝟙 A := by
    ext x
    exact a.apply_symm_apply x
  have hg : Function.Surjective g := by
    intro y
    refine ⟨e (T.affinePointMap a₂ y), ?_⟩
    change T.affinePointMap a₁ (e.symm (e (T.affinePointMap a₂ y))) = y
    rw [e.symm_apply_apply, ← MonoidHom.comp_apply, ← T.affinePointMap_comp, hₐ,
      T.affinePointMap_id]
    rfl
  have hgcont : Continuous g := (T.continuous_affinePointMap a₁ a.continuous).comp e.symm.continuous
  let Tcomm : CommGroupScheme (Spec (CommRingCat.of ℚ)) :=
    { toGrp := T, comm := hT.isCommMonObj }
  have hT' : HasRealApproximation T.X := torusRealApproximation Tcomm hT
  have heq : (fun d : RationalGroupPoints ℚ T =>
      g (RingPoint.changeRing (Algebra.ofId ℚ ℝ) (d : RingPoint ℚ T.X ℚ))) =
      fun d => infinite ℚ T (rational ℚ T d) := by
    funext d
    apply T.affinePointEvaluation_injective A
    funext b
    change T.affinePointEvaluation A (T.affinePointMap a₁
      (e.symm (RingPoint.changeRing (Algebra.ofId ℚ ℝ) (d : RingPoint ℚ T.X ℚ)))) b = _
    rw [GroupScheme.affinePointsRingPointHomeomorph_symm_apply]
    change T.affinePointEvaluation A
        (T.affinePointMap a₁
          (T.affinePointMap (CommAlgCat.ofHom (Algebra.ofId ℚ ℝ)) d)) b =
      T.affinePointEvaluation A
        (T.affinePointMap (CommAlgCat.ofHom
          (AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeles ℚ))) (rational ℚ T d)) b
    rw [GroupScheme.affinePointEvaluation_map, GroupScheme.affinePointEvaluation_map,
      GroupScheme.affinePointEvaluation_map, rational, GroupScheme.affinePointEvaluation_map]
    exact a.commutes _
  rw [← heq]
  exact (hg.denseRange (X := InfiniteAdelicGroupPoints ℚ T)).comp hT' hgcont

variable (G : GroupScheme (Spec (CommRingCat.of ℚ))) [IsAffine G.X.left] (f : G ⟶ T)

/-- An open adelic image in a torus meets every rational coset at infinity. -/
theorem exists_infinite_mul_image_of_isTorus (hT : IsTorus T)
    (hopen : IsOpenMap (map ℚ G T f)) (y : InfiniteAdelicGroupPoints ℚ T) :
    ∃ d : RationalGroupPoints ℚ T, ∃ b : InfiniteAdelicGroupPoints ℚ G,
      y = infinite ℚ T (rational ℚ T d) * infiniteMap ℚ G T f b := by
  let q := infiniteMap ℚ G T f
  have hq : IsOpen (Set.range q) := by
    rw [← Set.image_univ]
    exact isOpenMap_infiniteMap ℚ G T f hopen _ isOpen_univ
  let S := (fun z : InfiniteAdelicGroupPoints ℚ T => z⁻¹ * y) ⁻¹' Set.range q
  have hS : IsOpen S := hq.preimage (continuous_inv.mul continuous_const)
  have hy : y ∈ S := by
    change y⁻¹ * y ∈ Set.range q
    rw [inv_mul_cancel]
    exact ⟨1, q.map_one⟩
  obtain ⟨d, hd⟩ := (denseRange_infinite_rational_of_isTorus T hT).exists_mem_open hS ⟨y, hy⟩
  obtain ⟨b, hb⟩ := hd
  change q b = (infinite ℚ T (rational ℚ T d))⁻¹ * y at hb
  exact ⟨d, b, by change y = infinite ℚ T (rational ℚ T d) * q b
                  rw [hb, mul_inv_cancel_left]⟩

/-- An open adelic homomorphism to a rational torus that is onto at every
finite place meets every left coset of the rational subgroup in the adeles. -/
theorem exists_mul_map_inv_mem_rationalSubgroup_of_isTorus
    (hT : IsTorus T) (hopen : IsOpenMap (map ℚ G T f))
    (hfinite : ∀ v : FinitePlace ℚ,
      Function.Surjective (G.affinePointsTarget f (placeCompletion ℚ (.inr v))))
    (y : AdelicGroupPoints ℚ T) :
    ∃ b : AdelicGroupPoints ℚ G, y * (map ℚ G T f b)⁻¹ ∈ rationalSubgroup ℚ T :=
  exists_mul_map_inv_mem_rationalSubgroup ℚ G f hopen hfinite
    (exists_infinite_mul_image_of_isTorus T G f hT hopen) y

end Torus

end Langlands.Global.AdelicGroupPoints
