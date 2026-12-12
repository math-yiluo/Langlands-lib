import Langlands.Representation.Archimedean.HarishChandraFixedSliceForm
import Langlands.Representation.Archimedean.RealAdjointCentralizerQuadraticWeight

noncomputable section

open Filter Function LieAlgebra Module
open scoped ContDiff Manifold Topology

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

private abbrev inheritedFixedModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "F(" a ")" => realAdjointFixedSubalgebra I a
local notation "Fixed(" a ")" => inheritedFixedModule I a

/-- The fixed Lie algebra with the finite-basis norm used in Lie algebra
    descent. -/
def FixedLieAlgebraWithBasisNorm (a : G) : Type _ := F(a)

local notation "Based(" a ")" => FixedLieAlgebraWithBasisNorm I a

instance (a : G) : NormedAddCommGroup Based(a) := realLieAlgebraNorm (F(a))
instance (a : G) : NormedSpace ℝ Based(a) := realLieAlgebraNormedSpace (F(a))
instance (a : G) : FiniteDimensional ℝ Based(a) := inferInstanceAs (FiniteDimensional ℝ (F(a)))

/-- The identity from the basis norm of the fixed Lie algebra to its
    inherited norm as a subspace of the group Lie algebra. -/
def fixedLieAlgebraNormEquiv (a : G) : Based(a) ≃L[ℝ] Fixed(a) :=
  (show Based(a) ≃ₗ[ℝ] Fixed(a) from LinearEquiv.refl ℝ (F(a))).toContinuousLinearEquiv

@[simp]
theorem fixedLieAlgebraNormEquiv_apply (a : G) (x : Based(a)) :
    fixedLieAlgebraNormEquiv I a x = (show Fixed(a) from x) := rfl

private theorem bilinFormLaplacian_comp_linearEquiv
    {V W F ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype ι] [DecidableEq ι] (e : W ≃L[ℝ] V)
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (b : Basis ι ℝ V)
    (C : LinearMap.BilinForm ℝ W) (hC : C.Nondegenerate) (c : Basis ι ℝ W)
    (hpair : ∀ u v, C u v = B (e u) (e v)) (hc : ∀ i, e (c i) = b i)
    (f : V → F) (x : W) :
    bilinFormLaplacian C hC c (f ∘ e) x = bilinFormLaplacian B hB b f (e x) := by
  have hd : ⇑(C.dualBasis hC c) = fun i => e.symm (B.dualBasis hB b i) := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro i j
    rw [hpair, e.apply_symm_apply, hc, LinearMap.BilinForm.apply_dualBasis_left]
  have h := e.iteratedFDerivWithin_comp_right (s := Set.univ) f uniqueDiffOn_univ
    (x := x) (Set.mem_univ _) 2
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  unfold bilinFormLaplacian
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ 2 f (e x) (e ∘ Fin.snoc (fun _ : Fin 1 => C.dualBasis hC c i) (c i)) = _
  rw [Fin.comp_snoc, hc, hd]
  simp only [Function.comp_def, e.apply_symm_apply]

variable {a : G} {s : realAdjointFixedSubalgebra I a}

local notation "Z" => adjointCentralizer (K := ℝ) s
local notation "P" => LinearMap.range (ad ℝ (F(a)) s)

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

set_option maxHeartbeats 900000 in
/-- The weighted Lie algebra radial formula applied with the norm inherited
    by the fixed slice space. -/
theorem bilinFormLaplacian_fixed_adjointCentralizer_weighted
    {ι κ F : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : LinearMap.BilinForm ℝ (Fixed(a))) (hI : (show LinearMap.BilinForm ℝ (F(a)) from B).lieInvariant (F(a)))
    (hB : B.Nondegenerate)
    (hS : B.IsSymm) (hs : (ad ℝ (F(a)) s).IsSemisimple)
    (b : Basis ι ℝ (Fixed(a))) (bZ : Basis κ ℝ Z) {x : Z}
    (t : P ≃ₗ[ℝ] P) (ht : t.toLinearMap = adjointCentralizerTransverseAction s x)
    {f : Fixed(a) → F} (hf : ContDiffAt ℝ 2 f (x : F(a)))
    (hinv : ∀ u : F(a), ∀ᶠ z : Fixed(a) in 𝓝 (x : F(a)), fderiv ℝ f z (ad ℝ (F(a)) u z) = 0) :
    let BZ := B.restrict (Z).toSubmodule
    let hZ := nondegenerate_restrict_adjointCentralizer B hI hB hS hs
    let δ := adjointTransverseWeight s
    bilinFormLaplacian BZ hZ bZ (fun z : Z => δ z • f (z : F(a))) x =
      δ x • bilinFormLaplacian B hB b f (x : F(a)) +
        bilinFormLaplacian BZ hZ bZ δ x • f (x : F(a)) := by
  intro BZ hZ δ
  let e := fixedLieAlgebraNormEquiv I a
  let x₀ : Based(a) := (x : F(a))
  have hf' : ContDiffAt ℝ 2 (f ∘ e) x₀ := hf.comp x₀ e.contDiff.contDiffAt
  have hinv' (u : Based(a)) :
      ∀ᶠ z : Based(a) in 𝓝 x₀, fderiv ℝ (f ∘ e) z (ad ℝ (F(a)) u z) = 0 := by
    filter_upwards [e.continuous.continuousAt.eventually (hinv u)] with z hz
    rw [e.comp_right_fderiv]
    exact hz
  have hr := bilinFormLaplacian_adjointCentralizer_weighted B hI hB hS hs b bZ t ht hf' hinv'
  have he := bilinFormLaplacian_comp_linearEquiv e B hB b B hB b
    (fun _ _ => rfl) (fun _ => rfl) f x₀
  exact hr.trans (congrArg (fun r : F => δ x • r + bilinFormLaplacian BZ hZ bZ δ x • f (x : F(a))) he)

end Langlands.Archimedean
