import Langlands.HarmonicAnalysis.Distribution.BilinFormLaplacianTest
import Langlands.Representation.Archimedean.RealAdjointCentralizerQuadraticDistribution
import Langlands.Representation.Archimedean.RealAdjointQuadraticMovingBasis

/-! # Quadratic test transport on a real adjoint centralizer chart -/

noncomputable section

open Filter Module Set TopologicalSpace
open scoped ContDiff Distributions Topology
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

section TestOperators

variable {X O Y ι : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup O] [NormedSpace ℝ O] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Fintype ι] [DecidableEq ι] {Ω : Opens X} {U : Opens (O × Y)}

private theorem vectorFieldDivergenceTest_congr {V W : X → X}
    (hV : ContDiffOn ℝ ∞ V Ω) (hW : ContDiffOn ℝ ∞ W Ω) (h : EqOn V W Ω) :
    vectorFieldDivergenceTest hV = vectorFieldDivergenceTest hW := by
  apply ContinuousLinearMap.ext
  intro f
  ext x
  by_cases hx : x ∈ Ω
  · have heq : V =ᶠ[𝓝 x] W := Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) h
    rw [vectorFieldDivergenceTest_apply, vectorFieldDivergenceTest_apply,
      h hx, vectorFieldDivergence, vectorFieldDivergence, heq.fderiv_eq]
  · rw [TestFunction.zero_on_compl _ hx, TestFunction.zero_on_compl _ hx]

private theorem vectorFieldDivergenceTest_const_apply (u : X) (f : 𝓓(Ω, ℝ)) :
    vectorFieldDivergenceTest (contDiffOn_const (c := u)) f =
      -TestFunction.lineDerivCLM ℝ u f := by
  ext x
  rw [vectorFieldDivergenceTest_apply, neg_apply, lineDerivCLM_smoothTest_apply]
  simp [vectorFieldDivergence]

/-- The quadratic test operator of a bilinear form on the second factor of a product. -/
def verticalBilinFormLaplacianTestCLM (B : LinearMap.BilinForm ℝ Y)
    (hB : B.Nondegenerate) (b : Basis ι ℝ Y) : 𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
  ∑ i, (TestFunction.lineDerivCLM ℝ (n := ⊤) ((0 : O), b i)).comp
    (TestFunction.lineDerivCLM ℝ (0, B.dualBasis hB b i))

end TestOperators

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {s : L}

local notation "P" => LinearMap.range (LieAlgebra.ad ℝ L s)
local notation "Z" => adjointCentralizer (K := ℝ) s

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

section SplitBasis

variable {ι κ : Type*}

/-- Join a centralizer basis and a transverse basis in the ambient Lie algebra. -/
def realAdjointCentralizerSplitBasis (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (bZ : Basis ι ℝ Z) (bP : Basis κ ℝ P) : Basis (ι ⊕ κ) ℝ L :=
  (bZ.prod bP).map (realAdjointCentralizerSplit hs).toLinearEquiv

@[simp]
theorem realAdjointCentralizerSplitBasis_inl (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (bZ : Basis ι ℝ Z) (bP : Basis κ ℝ P) (i : ι) :
    realAdjointCentralizerSplitBasis hs bZ bP (.inl i) = (bZ i : L) := by
  rw [realAdjointCentralizerSplitBasis, Basis.map_apply, Basis.prod_apply]
  change (bZ i : L) + 0 = _
  exact add_zero _

@[simp]
theorem realAdjointCentralizerSplitBasis_inr (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (bZ : Basis ι ℝ Z) (bP : Basis κ ℝ P) (i : κ) :
    realAdjointCentralizerSplitBasis hs bZ bP (.inr i) = (bP i : L) := by
  rw [realAdjointCentralizerSplitBasis, Basis.map_apply, Basis.prod_apply]
  change 0 + (bP i : L) = _
  exact zero_add _

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem dualBasis_realAdjointCentralizerSplitBasis
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L)
    (hnd : B.Nondegenerate) (hSymm : B.IsSymm) (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (bZ : Basis ι ℝ Z) (bP : Basis κ ℝ P) :
    let cZ := (B.restrict (Z).toSubmodule).dualBasis
      (nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs) bZ
    let cP := (B.restrict P).dualBasis (nondegenerate_restrict_adjointRange B hB hnd hSymm hs) bP
    (B.dualBasis hnd (realAdjointCentralizerSplitBasis hs bZ bP) : (ι ⊕ κ) → L) =
      realAdjointCentralizerSplitBasis hs cZ cP := by
  intro cZ cP
  have horth (v : P) (z : Z) : B (v : L) (z : L) = 0 := by
    have hz : (z : L) ∈ B.orthogonal P := by
      rw [orthogonal_adjointRange_eq_centralizer B hB hnd]
      exact z.2
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hz) v v.2
  apply (B.dualBasis_eq_iff hnd _ _).mpr
  rintro (i | i) (j | j)
  · simp only [realAdjointCentralizerSplitBasis_inl, Sum.inl.injEq]
    exact (B.restrict (Z).toSubmodule).apply_dualBasis_left
      (nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs) bZ i j
  · rw [realAdjointCentralizerSplitBasis_inl, realAdjointCentralizerSplitBasis_inr, hSymm.eq, horth]
    simp
  · rw [realAdjointCentralizerSplitBasis_inr, realAdjointCentralizerSplitBasis_inl, horth]
    simp
  · simp only [realAdjointCentralizerSplitBasis_inr, Sum.inr.injEq]
    exact (B.restrict P).apply_dualBasis_left
      (nondegenerate_restrict_adjointRange B hB hnd hSymm hs) bP i j

end SplitBasis

section Transport

variable {d : ℕ}

local notation "E" => (Fin d → ℝ) × Z

theorem contDiffOn_verticalCentralizerRadialDrift
    {κ : Type*} [Fintype κ] {U : Opens E}
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple) (cP : Basis κ ℝ P) (bP : κ → P)
    (hx : ∀ p ∈ U, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + p.2))) :
    ContDiffOn ℝ ∞ (fun p : E ↦ ((0 : Fin d → ℝ),
      realAdjointCentralizerRadialDrift hs cP bP (⟨s, lie_self s⟩ + p.2))) U := by
  exact contDiffOn_const.prodMk
    ((contDiffOn_realAdjointCentralizerRadialDrift hs cP bP).comp
      (contDiff_const.add contDiff_snd).contDiffOn hx)

set_option maxHeartbeats 1500000 in
/-- On the invertible transverse locus, the normalized chart restriction of the
ambient quadratic action is the vertical quadratic action plus the radial drift. -/
theorem eval_jacobianNormalizedRealAdjointCentralizer_bilinFormLaplacianTest
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {e : OpenPartialHomeomorph E L} {b : Fin d → L} {U : Opens E}
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hf : EqOn e (realAdjointAffineSlice b s (realAdjointCentralizerInclusion s)) e.source)
    (M : E ≃L[ℝ] L) (hU : U ≤ chartSource e)
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (hx : ∀ p ∈ e.source, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + p.2)))
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L)
    (hnd : B.Nondegenerate) (hSymm : B.IsSymm) (bZ : Basis ι ℝ Z) (bP : Basis κ ℝ P)
    {T : 𝓓'(chartTarget e, ℂ)} (hT : IsInvariantUnderLinearFields continuousRealLieAdjoint T)
    (f : 𝓓(U, ℝ)) :
    let cP := (B.restrict P).dualBasis (nondegenerate_restrict_adjointRange B hB hnd hSymm hs) bP
    let hVd := contDiffOn_verticalCentralizerRadialDrift hs cP bP
      (fun p hp ↦ hx p (hU hp))
    T (bilinFormLaplacianTestCLM B hnd (realAdjointCentralizerSplitBasis hs bZ bP)
      (jacobianNormalizedOpenChartTestCLM he hi M hU (A := chartTarget e) Subset.rfl f)) =
    jacobianNormalizedOpenChartDistribution he hi M hU Subset.rfl T
      (verticalBilinFormLaplacianTestCLM (Y := Z) (U := U) (B.restrict (Z).toSubmodule)
        (nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs) bZ f +
        vectorFieldDivergenceTest hVd f) := by
  intro cP hVd
  let BZ := B.restrict (Z).toSubmodule
  let hZ := nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs
  let cZ : Basis ι ℝ Z := BZ.dualBasis hZ bZ
  let bb := realAdjointCentralizerSplitBasis hs bZ bP
  let cc := realAdjointCentralizerSplitBasis hs cZ cP
  let I := jacobianNormalizedOpenChartTestCLM he hi M hU (A := chartTarget e) Subset.rfl
  let D := jacobianNormalizedOpenChartDistribution he hi M hU Subset.rfl T
  let W (i : ι ⊕ κ) := realAdjointMovedVector e b (bb i)
  let V (i : ι ⊕ κ) := realAdjointMovedVector e b (cc i)
  let hW (i : ι ⊕ κ) := contDiffOn_realAdjointMovedVector (b := b) hi (bb i)
  let hV (i : ι ⊕ κ) := contDiffOn_realAdjointMovedVector (b := b) hi (cc i)
  let C (y : L) := ∑ i, fderiv ℝ (W i) y (V i y)
  let hC : ContDiffOn ℝ ∞ C e.target := ContDiffOn.sum fun i _ ↦
    ((hW i).fderiv_of_isOpen e.open_target (by simp)).clm_apply (hV i)
  let A (y : L) : L ≃ₗ[ℝ] L := (realAdjointParameterBilinIsometry b (e.symm y).1 B hB).toLinearEquiv
  have hdual : (B.dualBasis hnd bb : (ι ⊕ κ) → L) = cc :=
    dualBasis_realAdjointCentralizerSplitBasis B hB hnd hSymm hs bZ bP
  have hmoving := bilinFormLaplacianTestCLM_eq_movingBasis (Ω := chartTarget e)
    B hnd bb hV hW A
    (fun y _ ↦ (realAdjointParameterBilinIsometry b (e.symm y).1 B hB).map_app')
    (fun y _ i ↦ by
      rw [congrFun hdual i]
      exact (realAdjointParameterBilinIsometry_apply b (e.symm y).1 B hB (cc i)).symm)
    (fun y _ i ↦
      (realAdjointParameterBilinIsometry_apply b (e.symm y).1 B hB (bb i)).symm)
  have htransport {F : L → L} (hF : ContDiffOn ℝ ∞ F e.target) (g : 𝓓(U, ℝ)) :
      T (vectorFieldDivergenceTest hF (I g)) =
        D (vectorFieldDivergenceTest ((contDiffOn_chartVectorField he hi hF).mono hU) g) :=
    (DFunLike.congr_fun
      (jacobianNormalizedOpenChartDistribution_comp_vectorFieldDivergenceTest_of_contDiffOn
        he hi M hU Subset.rfl T hF) g).symm
  have hpair (i : ι ⊕ κ) :
      T (vectorFieldDivergenceTest (hW i) (vectorFieldDivergenceTest (hV i) (I f))) =
        D (vectorFieldDivergenceTest ((contDiffOn_chartVectorField he hi (hW i)).mono hU)
          (vectorFieldDivergenceTest ((contDiffOn_chartVectorField he hi (hV i)).mono hU) f)) := by
    have hv : I (vectorFieldDivergenceTest ((contDiffOn_chartVectorField he hi (hV i)).mono hU) f) =
        vectorFieldDivergenceTest (hV i) (I f) :=
      DFunLike.congr_fun
        (jacobianNormalizedOpenChartTestCLM_comp_vectorFieldDivergenceTest_of_contDiffOn
          he hi M hU (A := chartTarget e) Subset.rfl (hV i)) f
    rw [← hv, htransport]
  have hWZ (i : ι) {p : E} (hp : p ∈ e.source) :
      chartVectorField e (W (.inl i)) p = (0, bZ i) := by
    simpa only [W, bb, realAdjointCentralizerSplitBasis_inl] using
      chartVectorField_realAdjointMovedVector_centralizer he hi hf (bZ i) hp
  have hVZ (i : ι) {p : E} (hp : p ∈ e.source) :
      chartVectorField e (V (.inl i)) p = (0, cZ i) := by
    simpa only [V, cc, realAdjointCentralizerSplitBasis_inl] using
      chartVectorField_realAdjointMovedVector_centralizer he hi hf (cZ i) hp
  have hpairZ (i : ι) :
      T (vectorFieldDivergenceTest (hW (.inl i)) (vectorFieldDivergenceTest (hV (.inl i)) (I f))) =
        D (TestFunction.lineDerivCLM ℝ (n := ⊤) (0, bZ i)
          (TestFunction.lineDerivCLM ℝ (0, cZ i) f)) := by
    rw [hpair,
      vectorFieldDivergenceTest_congr _ contDiffOn_const (fun p hp ↦ hVZ i (hU hp)),
      vectorFieldDivergenceTest_congr _ contDiffOn_const (fun p hp ↦ hWZ i (hU hp))]
    simp only [vectorFieldDivergenceTest_const_apply, map_neg, neg_neg]
  have hpairP (i : κ) :
      T (vectorFieldDivergenceTest (hW (.inr i)) (vectorFieldDivergenceTest (hV (.inr i)) (I f))) = 0 := by
    rw [hpair]
    apply eval_jacobianNormalizedRealAdjointCentralizer_transverseField_eq_zero he hi hf M hU
      Subset.rfl hs (fun p hp ↦ hx p (hU hp)) hT (hW (.inr i))
    intro p hp
    simp only [bb, realAdjointCentralizerSplitBasis_inr, realAdjointMovedVector, e.left_inv (hU hp),
      ← coe_realAdjointParameterEquiv]
    let A₀ := realAdjointParameterEquiv b p.1
    change A₀.symm (A₀ (bP i : L)) ∈ P
    rw [A₀.symm_apply_apply]
    exact (bP i).2
  let drift (p : E) := realAdjointCentralizerRadialDrift hs cP bP (⟨s, lie_self s⟩ + p.2)
  let Wd (y : L) := adjointParameterProduct b (e.symm y).1 (drift (e.symm y) : L)
  have hdrift : ContDiffOn ℝ ∞ drift e.source :=
    (contDiffOn_verticalCentralizerRadialDrift (U := chartSource e) hs cP bP hx).snd
  have hWd : ContDiffOn ℝ ∞ Wd e.target :=
    ((contDiff_adjointParameterProduct b).comp_contDiffOn hi.fst).clm_apply
      (((realAdjointCentralizerInclusion s).contDiff.comp_contDiffOn hdrift).comp hi e.symm.mapsTo)
  have hWd' : EqOn (chartVectorField e Wd) (fun p : E ↦ (0, drift p)) U := by
    intro p hp
    simpa only [chartVectorField, Wd, realAdjointMovedVector, e.left_inv (hU hp)] using
      chartVectorField_realAdjointMovedVector_centralizer he hi hf (drift p) (hU hp)
  have hzeroZ (i : ι) {p : E} (hp : p ∈ e.source) :
      fderiv ℝ (W (.inl i)) (e p) (V (.inl i) (e p)) = 0 := by
    have hq : (fderiv ℝ e.symm (e p) (V (.inl i) (e p))).1 = 0 :=
      congrArg Prod.fst (hVZ i hp)
    change fderiv ℝ (realAdjointMovedVector e b (bb (.inl i))) (e p) (V (.inl i) (e p)) = 0
    rw [fderiv_realAdjointMovedVector hi _ _ (e.map_source hp), e.left_inv hp, hq,
      realAdjointMovedVector, e.left_inv hp, ← fderiv_adjointParameterProduct_apply, map_zero]
    rfl
  have hCsum {p : E} (hp : p ∈ e.source) :
      C (e p) = ∑ i, fderiv ℝ (realAdjointMovedVector e b (bP i : L)) (e p)
        (realAdjointMovedVector e b (cP i : L) (e p)) := by
    simp only [C, Fintype.sum_sum_type, hzeroZ _ hp, Finset.sum_const_zero, zero_add, V, W, bb, cc,
      realAdjointCentralizerSplitBasis_inr]
  have hCplus :
      T (vectorFieldDivergenceTest (hC.add hWd) (I f)) = 0 := by
    rw [htransport]
    apply eval_jacobianNormalizedRealAdjointCentralizer_transverseField_eq_zero he hi hf M hU
      Subset.rfl hs (fun p hp ↦ hx p (hU hp)) hT (hC.add hWd)
    intro p hp
    simp only [map_add, hCsum (hU hp), Wd, e.left_inv (hU hp), ← coe_realAdjointParameterEquiv]
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    exact realAdjointMovedVector_transverseCorrection he hi hf hs cP bP (hU hp) (hx p (hU hp))
  have hCval : T (vectorFieldDivergenceTest hC (I f)) =
      -D (vectorFieldDivergenceTest hVd f) := by
    have ht : vectorFieldDivergenceTest hC =
        vectorFieldDivergenceTest (hC.add hWd) -
          vectorFieldDivergenceTest (Ω := chartTarget e) hWd := by
      rw [← vectorFieldDivergenceTest_sub (hC.add hWd) hWd]
      exact vectorFieldDivergenceTest_congr _ _ fun y _ ↦ (add_sub_cancel_right (C y) (Wd y)).symm
    rw [ht, sub_apply, map_sub, hCplus, zero_sub, htransport,
      vectorFieldDivergenceTest_congr _ hVd hWd']
  have hEval : bilinFormLaplacianTestCLM B hnd bb (I f) =
      (∑ i, vectorFieldDivergenceTest (hW i) (vectorFieldDivergenceTest (hV i) (I f))) -
        vectorFieldDivergenceTest hC (I f) := by
    rw [hmoving, sub_apply, sum_apply]
    rfl
  let F (i : ι ⊕ κ) :=
    T (vectorFieldDivergenceTest (hW i) (vectorFieldDivergenceTest (hV i) (I f)))
  let LZ := verticalBilinFormLaplacianTestCLM (Y := Z) (U := U) BZ hZ bZ
  have hsumZ : (∑ i : ι, F (.inl i)) = D (LZ f) := by
    calc
      _ = ∑ i : ι, D (TestFunction.lineDerivCLM ℝ (n := ⊤) (0, bZ i)
        (TestFunction.lineDerivCLM ℝ (0, cZ i) f)) :=
        Finset.sum_congr rfl fun i _ ↦ hpairZ i
      _ = _ := by
        unfold LZ verticalBilinFormLaplacianTestCLM
        rw [sum_apply, map_sum]
        rfl
  have hsumP : (∑ i : κ, F (.inr i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hpairP i
  have hsum : (∑ i, F i) = D (LZ f) := by
    rw [Fintype.sum_sum_type, hsumZ, hsumP, add_zero]
  change T (bilinFormLaplacianTestCLM B hnd bb (I f)) =
    D (LZ f + vectorFieldDivergenceTest hVd f)
  calc
    _ = (∑ i, F i) - T (vectorFieldDivergenceTest hC (I f)) := by
      rw [hEval, map_sub, map_sum]
    _ = _ := by rw [hsum, hCval, sub_neg_eq_add, map_add]

end Transport

end Langlands.Archimedean
