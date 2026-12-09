import Langlands.Analysis.IntegrableLinearKernelContinuity
import Langlands.Analysis.Meromorphic.MeromorphicLinearEvaluation
import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing

/-!
# Continuous linear evaluation of continued intertwining operators

For a fixed output point of the adelic cover, evaluation of a continued intertwining
operator at a regular parameter is a continuous linear form on a sequential barrelled
Baire space of sections with continuous point evaluations.
-/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped Manifold

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
  Langlands.Analysis Langlands.Analysis.Meromorphic NumberField
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (μ : @Measure (Adeles K) (borel (Adeles K))) (hμ : IsCovolumeOneAdeleHaar μ)
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
  (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
  {V : Type*} [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [SequentialSpace V] [BarrelledSpace ℂ V] [BaireSpace V] [MeasurableSpace V] [BorelSpace V]
  (j : V →ₗ[ℂ] D.cocycle.Extension → ℂ)
  (hj : ∀ v, j v ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
  (heval : ∀ x, Continuous (fun v => j v x))

include hμ hω hl hj heval

omit [BaireSpace V] [MeasurableSpace V] [BorelSpace V] in
/-- In the common chamber of convergence, evaluation is the integral of a continuous
linear kernel, multiplied by the output height factor. -/
theorem exists_linearEvaluation_kpNormalizedIntertwining
    (w : Equiv.Perm (Fin r)) (g : D.cocycle.Extension)
    {ν : Fin r → ℂ} (hν : ν ∈ kpEisensteinConvergenceSet l) :
    ∃ L : V →L[ℂ] ℂ, ∀ v,
      L v = kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w
        (flatBorelFamily (kpNumberFieldAdelicProjection D) (j v) ν) ν g := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let x (Y : permutationInversions r w⁻¹ → Adeles K) :=
    (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
      borelUnipotentLift U (weylInversionMatrix w Y) * g
  let ev (a : D.cocycle.Extension) : V →L[ℂ] ℂ :=
    ⟨(LinearMap.proj a).comp j, heval a⟩
  let kernel (Y : permutationInversions r w⁻¹ → Adeles K) : V →L[ℂ] ℂ :=
    borelHeightCharacter ν (exists_isBorelIwasawaDiagonal (p (x Y))).choose • ev (x Y)
  have hint (v : V) : Integrable (fun Y => kernel Y v) (Measure.pi fun _ => μ) :=
    (kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ μ hμ hω hl
      (hj v) (isFlatBorelFamily_flatBorelFamily p (j v)) hν g).1 w
  obtain ⟨I, hI⟩ :=
    (integrableLinearKernelContinuity (Measure.pi fun _ => μ) kernel hint).2
  refine ⟨borelHeightCharacter (-fun i => ν (w⁻¹ i))
    (exists_isBorelIwasawaDiagonal (p g)).choose • I, fun v => ?_⟩
  rw [smul_apply, hI]
  rfl

/-- A family of scalar meromorphic continuations for all inputs in the section model,
on a common holomorphy domain, gives continuous linear evaluation at every point of
that domain. -/
def kpContinuedIntertwiningEvaluation
    (w : Equiv.Perm (Fin r)) (g : D.cocycle.Extension)
    (M : V → (Fin r → ℂ) → D.cocycle.Extension → ℂ) {U : Set (Fin r → ℂ)}
    (hM : ∀ v g', IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M v ν g') U)
    (hMc : letI := D.adelicTopology
      ∀ v, IsKPIntertwiningContinuation (kpNumberFieldAdelicProjection D)
        (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w)
        w (j v) (M v)) :
    {L : U → V →L[ℂ] ℂ // ∀ z v, L z v = M v z g} := by
  let S (v : V) (ν : Fin r → ℂ) :=
    kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w
      (flatBorelFamily (kpNumberFieldAdelicProjection D) (j v) ν) ν
  let F (v : V) (ν : Fin r → ℂ) := kpChamberGlue l (S v) (M v) ν g
  have hglue (v : V) :=
    isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining D c hOpen hπ hA σ hσ μ hμ hω hl
      (hj v) (isFlatBorelFamily_flatBorelFamily _ (j v)) w (hMc v) (hM v)
  have hF (v : V) : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (F v)
      (U ∪ kpEisensteinConvergenceSet l) := (hglue v).2 g
  have hpatch (z : Fin r → ℂ) (hz : z ∈ kpEisensteinConvergenceSet l) :
      ∃ L : V →L[ℂ] ℂ, ∀ v, L v = F v z := by
    obtain ⟨L, hL⟩ := exists_linearEvaluation_kpNormalizedIntertwining D c hOpen hπ hA σ hσ μ hμ
      hω hl j hj heval w g hz
    exact ⟨L, fun v => (hL v).trans (congrFun (kpChamberGlue_of_mem l (S v) (M v) hz) g).symm⟩
  have hne : (kpEisensteinConvergenceSet l).Nonempty :=
    (isOpen_kpEisensteinConvergenceSet_inter_regular l 0).2.mono inter_subset_left
  let L (z : U) : V →L[ℂ] ℂ :=
    meromorphicLinearEvaluation (isOpen_kpEisensteinConvergenceSet l) hne hF hpatch z
      (Or.inl z.property)
  exact ⟨L, fun z v => congrFun ((hglue v).1 z z.property) g⟩

end Langlands.KazhdanPatterson
