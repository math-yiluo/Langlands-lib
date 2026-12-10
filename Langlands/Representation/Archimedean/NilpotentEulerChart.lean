import Langlands.Geometry.Manifold.NilpotentAdjointCoordinates
import Langlands.HarmonicAnalysis.Distribution.ChartDivergenceTransport
import Langlands.HarmonicAnalysis.Distribution.NormalizedProductChartDescent
import Langlands.HarmonicAnalysis.Distribution.NormalEulerTest

/-!
# Euler differentiation in nilpotent adjoint coordinates

After subtracting an infinitesimal adjoint field with a smooth coefficient,
the ambient Euler field is the linear dilation in the transverse variables.
-/

noncomputable section

open Filter Module Set Topology TopologicalSpace
open scoped Manifold ContDiff Distributions
open Langlands.Algebra Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "𝔤" => GroupLieAlgebra I G

private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- Half the Cartan element transported by the conjugator of the adjoint
coordinate chart. -/
def adjointSliceCartan (h : E) (P W : Submodule ℝ E) (p : P × W) : E :=
  (1 / 2 : ℝ) • groupTangentConjugation I (subspaceParameterProduct I P (-p.1) : G) h

theorem contDiff_adjointSliceCartan (h : E) (P W : Submodule ℝ E) :
    ContDiff ℝ ∞ (adjointSliceCartan (G := G) I h P W) := by
  have hg : ContMDiff 𝓘(ℝ, P × W) I ∞
      (fun p : P × W => (subspaceParameterProduct I P (-p.1) : G)) :=
    (contMDiff_subspaceParameterProduct I P).comp (contDiff_fst.neg.contMDiff)
  have hAd := ((contMDiff_groupTangentConjugation I).comp hg).contDiff
  exact (hAd.clm_apply contDiff_const).const_smul _

private theorem fderiv_adjointNormalSlice_vertical (x : E) {P W : Submodule ℝ E}
    {e : OpenPartialHomeomorph (P × W) E} (he : ContDiffOn ℝ ∞ e e.source)
    (heq : EqOn (adjointNormalSlice (G := G) I x P W) e e.source)
    {p : P × W} (hp : p ∈ e.source) (v : W) :
    fderiv ℝ e p (0, v) =
      groupTangentConjugation I (subspaceParameterProduct I P (-p.1) : G) (v : E) := by
  let k (w : W) : P × W := (p.1, w)
  let j : W →L[ℝ] P × W := ContinuousLinearMap.inr ℝ P W
  have hk : HasFDerivAt k j p.2 := by
    exact ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) p.2)).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hkp : Tendsto k (𝓝 p.2) (𝓝 p) := hk.continuousAt
  have hd : HasFDerivAt e (fderiv ℝ e p) (k p.2) :=
    ((he.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  let A : E →L[ℝ] E := groupTangentConjugation I (subspaceParameterProduct I P (-p.1) : G)
  have hd₂ : HasFDerivAt (fun w : W => A (x + (w : E))) (A.comp W.subtypeL) p.2 :=
    A.hasFDerivAt.comp p.2 (W.subtypeL.hasFDerivAt.const_add x)
  have hloc : (e : P × W → E) ∘ k =ᶠ[𝓝 p.2] fun w => A (x + (w : E)) := by
    filter_upwards [hkp.eventually (e.open_source.mem_nhds hp)] with w hw
    exact (heq hw).symm
  have h := (hd.comp p.2 hk).unique (hd₂.congr_of_eventuallyEq hloc)
  exact DFunLike.congr_fun h v

variable {W : Submodule ℝ E}

/-- The normal dilation written on the normed model of the normal space. -/
def nilpotentNormalDilationCLM {x : 𝔤} (d : NilpotentNormalEulerData x)
    (hW : (W : Submodule ℝ 𝔤) = d.normal) : W →L[ℝ] W :=
  let e := LinearEquiv.ofEq W d.normal hW
  let T : W →ₗ[ℝ] W := e.symm.conj d.dilation
  LinearMap.toContinuousLinearMap T

/-- The field with zero orbit component and the nilpotent Euler dilation
in the normal component. -/
def nilpotentNormalEulerField {x : 𝔤} (d : NilpotentNormalEulerData x)
    (hW : (W : Submodule ℝ 𝔤) = d.normal) (P : Submodule ℝ E) : P × W →L[ℝ] P × W :=
  (ContinuousLinearMap.inr ℝ P W).comp
    ((nilpotentNormalDilationCLM I d hW).comp (ContinuousLinearMap.snd ℝ P W))

/-- The ambient image of the normal field is the Euler vector minus the
infinitesimal adjoint action of the transported half Cartan element. -/
theorem fderiv_adjointNormalSlice_normalEuler {x : 𝔤} (d : NilpotentNormalEulerData x)
    (hW : (W : Submodule ℝ 𝔤) = d.normal) {P : Submodule ℝ E}
    {e : OpenPartialHomeomorph (P × W) E} (he : ContDiffOn ℝ ∞ e e.source)
    (heq : EqOn (adjointNormalSlice (G := G) I x P W) e e.source)
    {p : P × W} (hp : p ∈ e.source) :
    fderiv ℝ e p (nilpotentNormalEulerField I d hW P p) =
      e p - continuousLieAdjoint (G := G) I (adjointSliceCartan (G := G) I d.cartan P W p) (e p) := by
  change fderiv ℝ e p (0, nilpotentNormalDilationCLM I d hW p.2) = _
  rw [fderiv_adjointNormalSlice_vertical I x he heq hp]
  let a : G := subspaceParameterProduct I P (-p.1)
  let φ := groupTangentConjugationLieEquiv I a
  let w : d.normal := LinearEquiv.ofEq W d.normal hW p.2
  let y : 𝔤 := x + d.normal.subtype w
  have hd : d.normal.subtype (d.dilation w) = y - (1 / 2 : ℝ) • ⁅d.cartan, y⁆ := by
    change (w : 𝔤) - (1 / 2 : ℝ) • ⁅d.cartan, (w : 𝔤)⁆ = _
    simp only [y, Submodule.subtype_apply, lie_add, d.lie_cartan_eq, smul_add, smul_smul]
    module
  rw [← heq hp, continuousLieAdjoint_apply]
  change φ (d.normal.subtype (d.dilation w)) =
    φ y - ⁅(1 / 2 : ℝ) • φ d.cartan, φ y⁆
  rw [hd, map_sub, map_smul, φ.map_lie, smul_lie]

/-- The infinitesimal adjoint invariance condition on a distribution in
the normed model of the Lie algebra. -/
def IsLieAdjointInvariantDistribution (D : 𝓓'((⊤ : Opens E), ℂ)) : Prop :=
  ∀ z : E, D.comp (vectorFieldDivergenceTest
    (continuousLieAdjoint (G := G) I z).contDiff.contDiffOn) = 0

omit [I.Boundaryless] [T2Space G] in
private theorem divergenceTest_nilpotentNormalEulerField {x : 𝔤}
    (d : NilpotentNormalEulerData x) (hW : (W : Submodule ℝ 𝔤) = d.normal)
    {P : Submodule ℝ E} {U : Opens P} {V : Opens W}
    (f : 𝓓(productTestDomain U V, ℝ)) :
    vectorFieldDivergenceTest (nilpotentNormalEulerField I d hW P).contDiff.contDiffOn f =
      shiftedNormalEulerTest (nilpotentNormalDilationCLM I d hW)
        (LinearMap.trace ℝ d.normal d.dilation) f := by
  let A := nilpotentNormalDilationCLM I d hW
  let N := nilpotentNormalEulerField I d hW P
  have hN : N.toLinearMap = LinearMap.prodMap (0 : End ℝ P) A.toLinearMap := rfl
  have hA : LinearMap.trace ℝ W A.toLinearMap = LinearMap.trace ℝ d.normal d.dilation :=
    LinearMap.trace_conj' d.dilation (LinearEquiv.ofEq W d.normal hW).symm
  ext p
  rw [vectorFieldDivergenceTest_apply, shiftedNormalEulerTest_apply]
  have hdiv : vectorFieldDivergence N p = LinearMap.trace ℝ d.normal d.dilation := by
    rw [vectorFieldDivergence, N.fderiv, hN, LinearMap.trace_prodMap', map_zero, zero_add, hA]
  change -(fderiv ℝ f p (0, A p.2) + f p * vectorFieldDivergence N p) =
    -fderiv ℝ f p (0, A p.2) - LinearMap.trace ℝ d.normal d.dilation * f p
  rw [hdiv]
  ring

/-- In a normalized adjoint chart the ambient Euler action on an
infinitesimally invariant distribution becomes the normal Euler action
with the trace of the normal dilation as its correction. -/
theorem normalizedAdjointChart_euler {x : 𝔤} (d : NilpotentNormalEulerData x)
    (hW : (W : Submodule ℝ 𝔤) = d.normal) {P : Submodule ℝ E}
    {e : OpenPartialHomeomorph (P × W) E}
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (heq : EqOn (adjointNormalSlice (G := G) I x P W) e e.source)
    (L : (P × W) ≃L[ℝ] E) {U : Opens P} {V : Opens W}
    (hΩ : productTestDomain U V ≤ chartSource e)
    (D : 𝓓'((⊤ : Opens E), ℂ)) (hD : IsLieAdjointInvariantDistribution (G := G) I D)
    (f : 𝓓(productTestDomain U V, ℝ)) :
    normalizedProductChartDistribution he hei L hΩ
        (D.comp (vectorFieldDivergenceTest contDiff_id.contDiffOn)) f =
      normalizedProductChartDistribution he hei L hΩ D
        (shiftedNormalEulerTest (nilpotentNormalDilationCLM I d hW)
          (LinearMap.trace ℝ d.normal d.dilation) f) := by
  let Ω := productTestDomain U V
  let b := Module.finBasis ℝ E
  let N := nilpotentNormalEulerField I d hW P
  let C := chartVectorField e id
  let M := adjointSliceCartan (G := G) I d.cartan P W
  let Z (i : Fin (finrank ℝ E)) := continuousLieAdjoint (G := G) I (b i)
  let Y (i : Fin (finrank ℝ E)) := chartVectorField e (Z i)
  let β (i : Fin (finrank ℝ E)) (p : P × W) := b.coord i (M p)
  let hC : ContDiffOn ℝ ∞ C Ω :=
    (contDiffOn_chartVectorField he hei contDiff_id.contDiffOn).mono hΩ
  let hN : ContDiffOn ℝ ∞ N Ω := N.contDiff.contDiffOn
  have hY (i : Fin (finrank ℝ E)) : ContDiffOn ℝ ∞ (Y i) Ω :=
    (contDiffOn_chartVectorField he hei (Z i).contDiff.contDiffOn).mono hΩ
  have hβ (i : Fin (finrank ℝ E)) : ContDiffOn ℝ ∞ (β i) Ω :=
    ((b.coord i).toContinuousLinearMap.contDiff.comp
      (contDiff_adjointSliceCartan (G := G) I d.cartan P W)).contDiffOn
  have hsum : ∀ p ∈ Ω, (C - N) p = ∑ i, β i p • Y i p := by
    intro p hp
    let K := fderiv ℝ e.symm (e p)
    let A := continuousLieAdjoint (G := G) I
    let F := (ContinuousLinearMap.apply ℝ E (e p)).comp A
    have h := fderiv_chart_symm_apply_fderiv he hei (hΩ hp) (N p)
    rw [fderiv_adjointNormalSlice_normalEuler I d hW he heq (hΩ hp), map_sub] at h
    change C p - K (F (M p)) = N p at h
    have hM : ∑ i, β i p • b i = M p := b.sum_repr (M p)
    change C p - N p = _
    have hCN : C p - N p = K (F (M p)) :=
      sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
    rw [hCN]
    calc
      K (F (M p)) = K (F (∑ i, β i p • b i)) := congrArg (K ∘ F) hM.symm
      _ = ∑ i, β i p • Y i p := by
        simp only [map_sum, map_smul, F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
        rfl
  let T := normalizedProductChartDistribution he hei L hΩ D
  have hT (i : Fin (finrank ℝ E)) (g : 𝓓(Ω, ℝ)) :
      T (vectorFieldDivergenceTest (hY i) g) = 0 := by
    have h := DFunLike.congr_fun
      (jacobianNormalizedChartDistribution_comp_vectorFieldDivergenceTest he hei L hΩ D
        (Z i).contDiff) g
    change T (vectorFieldDivergenceTest (hY i) g) =
      jacobianNormalizedChartDistribution he hei L hΩ
        (D.comp (vectorFieldDivergenceTest (Z i).contDiff.contDiffOn)) g at h
    rw [hD (b i)] at h
    exact h
  have hz := eval_vectorFieldDivergenceTest_eq_zero_of_weighted hY hβ (hC.sub hN) hsum T hT f
  rw [vectorFieldDivergenceTest_sub hC hN, sub_apply, map_sub, sub_eq_zero] at hz
  have htransport := DFunLike.congr_fun
    (jacobianNormalizedChartDistribution_comp_vectorFieldDivergenceTest he hei L hΩ D
      contDiff_id) f
  change T (vectorFieldDivergenceTest hC f) = _ at htransport
  calc
    _ = T (vectorFieldDivergenceTest hC f) := htransport.symm
    _ = T (vectorFieldDivergenceTest hN f) := hz
    _ = _ := congrArg T (divergenceTest_nilpotentNormalEulerField I d hW f)

end Langlands.Archimedean
