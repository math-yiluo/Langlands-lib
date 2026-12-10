import Langlands.Covering.KazhdanPatterson.KPAdelicSphericalConvergence
import Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerHolomorphyProof

/-!
# Flat intertwining integrals on the inversion-root domain

The spherical convergence criterion provides a local integrable bound for
covered flat families. A finite box of parameter values controls the norm on
a neighborhood of each point of convergence.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter Metric NumberField KTheory
open _root_.MeasureTheory
open Langlands.Analysis.SeveralComplex Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic Langlands.Global.PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {r : ℕ}

/-- The parameter domain where the real exponent gaps exceed one on the
inversions of `w`. -/
def kpIntertwiningInversionConvergenceSet (w : Equiv.Perm (Fin r)) (l : Fin r → ℝ) :
    Set (Fin r → ℂ) :=
  {ν | ∀ p ∈ permutationInversions r w,
    1 < (l p.1 + (ν p.1).re) - (l p.2 + (ν p.2).re)}

private theorem kpIntertwiningInversionConvergenceSet_eq_iInter
    (w : Equiv.Perm (Fin r)) (l : Fin r → ℝ) :
    kpIntertwiningInversionConvergenceSet w l =
      ⋂ p : permutationInversions r w,
        {ν : Fin r → ℂ | 1 - l p.val.1 + l p.val.2 < (ν p.val.1).re - (ν p.val.2).re} := by
  ext ν
  constructor
  · intro h
    refine Set.mem_iInter.mpr fun p => ?_
    have hp := h p.val p.property
    change 1 - l p.val.1 + l p.val.2 < (ν p.val.1).re - (ν p.val.2).re
    linarith
  · intro h p hp
    have hgap := Set.mem_iInter.mp h ⟨p, hp⟩
    change 1 - l p.1 + l p.2 < (ν p.1).re - (ν p.2).re at hgap
    linarith

theorem isOpen_kpIntertwiningInversionConvergenceSet
    (w : Equiv.Perm (Fin r)) (l : Fin r → ℝ) :
    IsOpen (kpIntertwiningInversionConvergenceSet w l) := by
  rw [kpIntertwiningInversionConvergenceSet_eq_iInter]
  exact isOpen_iInter_of_finite fun p => isOpen_lt continuous_const (by fun_prop)

theorem convex_kpIntertwiningInversionConvergenceSet
    (w : Equiv.Perm (Fin r)) (l : Fin r → ℝ) :
    Convex ℝ (kpIntertwiningInversionConvergenceSet w l) := by
  rw [kpIntertwiningInversionConvergenceSet_eq_iInter]
  refine convex_iInter fun p => convex_halfSpace_gt ?_ _
  let reAt (i : Fin r) : (Fin r → ℂ) →ₗ[ℝ] ℝ :=
    Complex.reCLM.toLinearMap.comp (LinearMap.proj i)
  exact (reAt p.val.1 - reAt p.val.2).isLinear

variable {K : Type u} [Field K] [NumberField K]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K

set_option maxHeartbeats 1000000 in
/-- A continuous function on the cover bounded by the spherical weight
has an integrable intertwining integrand under the inversion-root gap condition. -/
theorem integrable_borelIntertwiningIntegrand_of_sphericalBound_of_inversions
    {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {p : E →* AdelicGL K r} {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)
    {μ : Measure (Adeles K)} (hμ : IsCovolumeOneAdeleHaar μ)
    {w : Equiv.Perm (Fin r)} {l : Fin r → ℝ}
    (hl : ∀ q ∈ permutationInversions r w, 1 < l q.1 - l q.2)
    {f : E → ℂ} (hf : Continuous f) {M : ℝ}
    (hbound : ∀ x, ‖f x‖ ≤ M * iwasawaWeight K r (fun i => l i + borelRho r i) (p x))
    (g : E) :
    Integrable (borelIntertwiningIntegrand U w f g) (Measure.pi fun _ => μ) := by
  have hint := integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight_of_inversions
    μ hμ w l hl (p g)
  have hcont : Continuous (borelIntertwiningIntegrand U w f g) :=
    hf.comp ((continuous_const.mul (continuous_borelUnipotentLift_weylInversionMatrix U w)).mul
      continuous_const)
  refine (hint.norm.const_mul M).mono' hcont.aestronglyMeasurable (ae_of_all _ fun Y => ?_)
  have h := hbound ((s (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
    borelUnipotentLift U (weylInversionMatrix w Y) * g)
  have hlinear :
      borelUnipotentLift (UnipotentLiftFamily.identity K r) (weylInversionMatrix w Y) =
        (borelMatrixUpperUnipotent (weylInversionMatrix w Y)).val :=
    map_borelUnipotentLift (UnipotentLiftFamily.identity K r) _
  simpa only [borelIntertwiningIntegrand, map_mul, map_inv, U.map_rational, map_borelUnipotentLift,
    hlinear, kpEisensteinSphericalWeight, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (iwasawaWeight_pos K r _ _).le] using h

variable {n : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (μ : Measure (Adeles K))

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ

/-- A flat family through a continuous function with a spherical bound has
absolutely convergent intertwining integrals on the inversion-root domain. -/
theorem integrable_borelIntertwiningIntegrand_flatBorelFamily_of_inversions
    (hμ : IsCovolumeOneAdeleHaar μ) {l : Fin r → ℝ} {f : E → ℂ}
    (hf : @Continuous _ _ D.adelicTopology _ f) (hbound : HasKPEisensteinSphericalBound D l f)
    (w : Equiv.Perm (Fin r)) (g : E) {ν : Fin r → ℂ}
    (hν : ν ∈ kpIntertwiningInversionConvergenceSet w l) :
    letI := D.adelicTopology
    Integrable (borelIntertwiningIntegrand U w (flatBorelFamily P f ν) g)
      (Measure.pi fun _ => μ) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨M, -, hM⟩ := hbound.flatBorelFamily D ν
  have hp : Continuous P := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hcont : Continuous (flatBorelFamily P f ν) := by
    change Continuous ((fun z : (Fin r → ℂ) × E => flatBorelFamily P f z.1 z.2) ∘
      fun x => (ν, x))
    exact (continuous_flatBorelFamily hp hf).comp (continuous_const.prodMk continuous_id)
  exact integrable_borelIntertwiningIntegrand_of_sphericalBound_of_inversions U hμ
    (w := w) (l := fun i => l i + (ν i).re) hν hcont hM g

/-- The holomorphy of a flat intertwining integral through a continuous function
with a spherical bound, on the domain given by the inversion-root gaps. -/
def KPIntertwiningInversionHolomorphyStatement (w : Equiv.Perm (Fin r)) (l : Fin r → ℝ)
    (f : E → ℂ) (g : E) : Prop :=
  letI := D.adelicTopology
  IsCovolumeOneAdeleHaar μ → Continuous f → HasKPEisensteinSphericalBound D l f →
    DifferentiableOn ℂ (fun ν => borelIntertwiningIntegral U μ w (flatBorelFamily P f ν) g)
      (kpIntertwiningInversionConvergenceSet w l)

theorem differentiableOn_borelIntertwiningIntegral_flatBorelFamily_of_inversions
    (w : Equiv.Perm (Fin r)) (l : Fin r → ℝ) (f : E → ℂ) (g : E) :
    KPIntertwiningInversionHolomorphyStatement D hOpen hπ hA σ hσ μ w l f g := by
  let := D.adelicTopology
  intro hμ hf hbound
  let G := fun ν => borelIntertwiningIntegrand U w (flatBorelFamily P f ν) g
  have hG (ν : Fin r → ℂ) (hν : ν ∈ kpIntertwiningInversionConvergenceSet w l) :
      Integrable (G ν) (Measure.pi fun _ => μ) :=
    integrable_borelIntertwiningIntegrand_flatBorelFamily_of_inversions
      D hOpen hπ hA σ hσ μ hμ hf hbound w g hν
  refine differentiableOn_integral_of_locally_integrable_bound (Measure.pi fun _ => μ) G
    (fun Y => (isFlatBorelFamily_flatBorelFamily P f).differentiable _) ?_
  intro ν₀ hν₀
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_kpIntertwiningInversionConvergenceSet w l) ν₀ hν₀
  have hδ : 0 < ε / 2 := by positivity
  have hvert (x : Fin r → Bool) :
      borelBoxVertex ν₀ (ε / 2) x ∈ kpIntertwiningInversionConvergenceSet w l :=
    hball (mem_ball.mpr ((dist_borelBoxVertex_le ν₀ hδ.le x).trans_lt (by linarith)))
  refine ⟨ε / 2, hδ, fun Y => ∑ x : Fin r → Bool, ‖G (borelBoxVertex ν₀ (ε / 2) x) Y‖,
    integrable_finsetSum _ fun x _ => (hG _ (hvert x)).norm, fun ν hν => ⟨?_, fun Y => ?_⟩⟩
  · exact (hG ν (hball (ball_subset_ball (by linarith) hν))).aestronglyMeasurable
  · exact norm_flatBorelFamily_le_sum_vertices P f ν₀ (abs_re_sub_le_of_mem_ball hν) _

end Langlands.KazhdanPatterson
