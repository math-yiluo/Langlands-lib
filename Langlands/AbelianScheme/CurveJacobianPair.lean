import Langlands.AbelianScheme.CurveAlbanese
import WeilConjectures.AlgebraicGeometry.Picard.Jacobian

/-! # Jacobian pairs of smooth proper curves over a field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))

/-- The graph `Γ_x ⊆ C ×_k T` of a `T`-point `x : T ⟶ C` of a separated `k`-scheme
`c : C ⟶ Spec k`, as a point of the Hilbert functor `Hilb^1_{C/k}(T)`: the closed subscheme
cut out by the kernel of the section `⟨x, 𝟙⟩ : T ⟶ C ×_k T`, finite locally free of degree one
over `T`. -/
def curveGraphDivisor [IsSeparated c] {T : Over (Spec (.of k))} (x : T.left ⟶ C)
    (hx : x ≫ c = T.hom) : (hilbertPresheaf c 1).obj (.op T) :=
  ⟨(pullback.lift x (𝟙 T.left) (by simp [hx]) : T.left ⟶ pullback c T.hom).ker,
    isHilbertSubscheme_ker_lift_id c x hx⟩

/-- On a smooth proper curve `c : C ⟶ Spec k`, the class `𝒪(Γ_x) ⊗ 𝒪(Γ_y)⁻¹` in `Pic (C ×_k T)`
of two `T`-points `x, y : T ⟶ C`, the family of divisor classes `[x] - [y]`. Its fibres have
degree `1 - 1 = 0`, so it is a section over `T` of the degree-zero Picard subfunctor. -/
def curvePointDifference [SmoothOfRelativeDimension 1 c] [IsProper c]
    {T : Over (Spec (.of k))} (x y : T.left ⟶ C) (hx : x ≫ c = T.hom) (hy : y ≫ c = T.hom) :
    (picardSubfunctorDegree c 0).toFunctor.obj (.op T) :=
  ⟨abelClass c (curveGraphDivisor c x hx) * (abelClass c (curveGraphDivisor c y hy))⁻¹,
    fun K _ _ t ↦ by
      have h₁ := abelClass_mem c (curveGraphDivisor c x hx) K t
      have h₂ := abelClass_mem c (curveGraphDivisor c y hy) K t
      have h₃ := picardFibreDegree_mul c t (abelClass c (curveGraphDivisor c y hy))⁻¹
        (abelClass c (curveGraphDivisor c y hy))
      rw [inv_mul_cancel, picardFibreDegree_one, h₂] at h₃
      rw [picardFibreDegree_mul, h₁]
      push_cast at h₃ ⊢
      omega⟩

/-- The class `[P₁] - [P₂]` on `C ×_k (C ×_k C)` of the two projections `C ×_k C ⟶ C`, a section
of the degree-zero Picard subfunctor over `C ×_k C`, which lies over `k` through the first
projection. -/
def curveDiagonalDifference [SmoothOfRelativeDimension 1 c] [IsProper c] :
    (picardSubfunctorDegree c 0).toFunctor.obj (.op (Over.mk (pullback.fst c c ≫ c))) :=
  curvePointDifference c (T := Over.mk (pullback.fst c c ≫ c)) (pullback.fst c c)
    (pullback.snd c c) rfl pullback.condition.symm

/-- A Jacobian pair of a smooth proper curve `c : C ⟶ Spec k`: an abelian variety `J` over `k`
representing the degree-zero Picard functor `Pic^0_{C/k}` (the fppf sheafification of the
functor of line bundles of fibrewise degree zero), by a representation `r` that turns the
tensor product of line bundles into the group law of `J`, together with the morphism
`F : C ×_k C ⟶ J` classifying the family of divisor classes `[P₁] - [P₂]`. -/
def IsCurveJacobianPair [SmoothOfRelativeDimension 1 c] [IsProper c]
    (J : AbelianScheme (Spec (.of k))) (F : pullback c c ⟶ J.X.left) : Prop :=
  ∃ r : (picardFunctorDegree c 0).obj.RepresentableBy J.X,
    IsPicardZeroMul c r ∧
      F = (r.homEquiv.symm ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
        (picardSubfunctorDegree c 0).toFunctor).app _ (curveDiagonalDifference c))).left

/-- Graphs are compatible with base change: the pullback of `Γ_x` along `C ×_k T' ⟶ C ×_k T`
is the graph of `φ ≫ x`. -/
theorem curveGraphDivisor_map [IsSeparated c] {T T' : Over (Spec (.of k))} (φ : T' ⟶ T)
    (x : T.left ⟶ C) (hx : x ≫ c = T.hom) :
    (hilbertPresheaf c 1).map φ.op (curveGraphDivisor c x hx) =
      curveGraphDivisor c (φ.left ≫ x) (by rw [Category.assoc, hx, Over.w φ]) :=
  Subtype.ext (ker_lift_id_comap_baseChangeMap c φ x hx (φ.left ≫ x)
    (by rw [Category.assoc, hx, Over.w φ]) rfl)

/-- The class `[x] - [y]` is compatible with base change. -/
theorem curvePointDifference_map [SmoothOfRelativeDimension 1 c] [IsProper c]
    {T T' : Over (Spec (.of k))} (φ : T' ⟶ T) (x y : T.left ⟶ C) (hx : x ≫ c = T.hom)
    (hy : y ≫ c = T.hom) :
    (picardSubfunctorDegree c 0).toFunctor.map φ.op (curvePointDifference c x y hx hy) =
      curvePointDifference c (φ.left ≫ x) (φ.left ≫ y) (by rw [Category.assoc, hx, Over.w φ])
        (by rw [Category.assoc, hy, Over.w φ]) := by
  apply Subtype.ext
  change Scheme.Pic.map (baseChangeMap c φ) (_ * _⁻¹) = _ * _⁻¹
  rw [← Scheme.Pic.mapHom_apply, map_mul, map_inv, Scheme.Pic.mapHom_apply,
    Scheme.Pic.mapHom_apply, pic_map_abelClass, pic_map_abelClass, curveGraphDivisor_map,
    curveGraphDivisor_map]

/-- The class `[x] - [x]` is trivial. -/
theorem curvePointDifference_val_eq_one [SmoothOfRelativeDimension 1 c] [IsProper c]
    {T : Over (Spec (.of k))} (x y : T.left ⟶ C) (hx : x ≫ c = T.hom) (hy : y ≫ c = T.hom)
    (hxy : x = y) : (curvePointDifference c x y hx hy).1 = (1 : (pullback c T.hom).Pic) := by
  subst hxy
  exact mul_inv_cancel (G := (pullback c T.hom).Pic) _

/-- A representation of `Pic^0_{C/k}` respecting the group laws sends the trivial class to the
unit: if `ℒ` is trivial, the point of `J` classifying it is `1`. -/
theorem homEquiv_symm_toSheafify_eq_one {J : Over (Spec (.of k))} [GrpObj J]
    {r : (picardFunctorDegree c 0).obj.RepresentableBy J} (hr : IsPicardZeroMul c r)
    {T : Over (Spec (.of k))} (L : (pullback c T.hom).Pic)
    (hL : L ∈ (picardSubfunctorDegree c 0).obj (.op T)) (h₁ : L = 1) :
    r.homEquiv.symm ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
      (picardSubfunctorDegree c 0).toFunctor).app (.op T) ⟨L, hL⟩) = 1 := by
  subst h₁
  have hLL : (1 : (pullback c T.hom).Pic) * 1 ∈ (picardSubfunctorDegree c 0).obj (.op T) := by
    rw [mul_one]
    exact hL
  have h := hr 1 1 hL hL hLL
  simp only [mul_one] at h
  exact mul_eq_left.mp h.symm

/-- The map `F` of a Jacobian pair is a morphism over `k`, with `C ×_k C` over `k` through the
first projection. -/
theorem IsCurveJacobianPair.comp_hom [SmoothOfRelativeDimension 1 c] [IsProper c]
    {J : AbelianScheme (Spec (.of k))} {F : pullback c c ⟶ J.X.left}
    (h : IsCurveJacobianPair c J F) : F ≫ J.X.hom = pullback.fst c c ≫ c := by
  obtain ⟨r, -, rfl⟩ := h
  exact Over.w _

/-- The map `F` of a Jacobian pair vanishes on the diagonal: on the diagonal the class
`[P₁] - [P₂]` is trivial. -/
theorem IsCurveJacobianPair.diagonal_comp [SmoothOfRelativeDimension 1 c] [IsProper c]
    {J : AbelianScheme (Spec (.of k))} {F : pullback c c ⟶ J.X.left}
    (h : IsCurveJacobianPair c J F) : pullback.diagonal c ≫ F = c ≫ η[J.X].left := by
  obtain ⟨r, hr, rfl⟩ := h
  let d : Over.mk c ⟶ Over.mk (pullback.fst c c ≫ c) :=
    Over.homMk (pullback.diagonal c) (by simp)
  let L := (picardSubfunctorDegree c 0).toFunctor.map d.op (curveDiagonalDifference c)
  have hL : L.1 = (1 : (pullback c (Over.mk c).hom).Pic) := by
    simp only [L, curveDiagonalDifference, curvePointDifference_map]
    refine curvePointDifference_val_eq_one c _ _ _ _ ?_
    change pullback.diagonal c ≫ pullback.fst c c = pullback.diagonal c ≫ pullback.snd c c
    simp
  have key : d ≫ r.homEquiv.symm ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
      (picardSubfunctorDegree c 0).toFunctor).app _ (curveDiagonalDifference c)) = 1 := by
    refine (r.comp_homEquiv_symm _ d).trans ?_
    refine Eq.trans (congrArg r.homEquiv.symm
      (NatTrans.naturality_apply (toSheafify _ _) d.op _).symm) ?_
    exact homEquiv_symm_toSheafify_eq_one c hr L.1 L.2 hL
  exact congrArg CommaMorphism.left key

/-- Every smooth proper geometrically connected curve over a field has a Jacobian pair: the
degree-zero Picard functor is represented by an abelian variety, by a representation turning
the tensor product of line bundles into the group law. -/
theorem exists_isCurveJacobianPair [SmoothOfRelativeDimension 1 c] [IsProper c]
    [GeometricallyConnected c] :
    ∃ (J : AbelianScheme (Spec (.of k))) (F : pullback c c ⟶ J.X.left),
      IsCurveJacobianPair c J F := by
  let : C.Over (Spec (.of k)) := ⟨c⟩
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 c›
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper c›
  have : GeometricallyConnected (C ↘ Spec (.of k)) := ‹GeometricallyConnected c›
  obtain ⟨J, _, r, hP, hS, hG, hr, -⟩ := exists_jacobian_of_geometricallyConnected (k := k) C _ rfl
  have : Smooth J.hom := hS.smooth
  let A : AbelianScheme (Spec (.of k)) :=
    { toCommGroupScheme := { toGrp := Grp.mk J } }
  exact ⟨A, _, r, hr, rfl⟩

end Langlands.AbelianScheme
