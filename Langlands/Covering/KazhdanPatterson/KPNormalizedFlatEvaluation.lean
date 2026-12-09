import Langlands.Analysis.HolomorphicFamilyBarrelledBounds
import Langlands.Analysis.IntegrableLinearKernelContinuity
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningRegularCocycle
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLinearity

/-!
# Seminorm bounds for normalized flat evaluations

On a sequential barrelled space of source sections with continuous point
evaluations, the normalized intertwining evaluation at a fixed group element is
locally bounded by continuous seminorms on the normalization strip.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Set Filter _root_.MeasureTheory
open Langlands.Analysis Langlands.Analysis.HolomorphicFamily Langlands.Analysis.Meromorphic
open Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
  {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "V" => (Fin r → ℂ)

private abbrev flatEvaluationStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

variable [Finite A]
  (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)
  (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
  (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
  (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
  (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

include hN hμ hω hl hχ hχinv hΛ in
/-- The normalized flat evaluation is additive in the source section throughout the strip. -/
theorem IsKPNormalizedIntertwiningFamily.add_flatValue (w : Equiv.Perm (Fin r))
    {f f' : E → ℂ} (hf : f ∈ S ω) (hf' : f' ∈ S ω)
    {ν : V} (hν : ν ∈ flatEvaluationStrip n l) :
    N w (flatBorelFamily P (f + f') ν) =
      N w (flatBorelFamily P f ν) + N w (flatBorelFamily P f' ν) := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have hsum : f + f' ∈ S ω := Submodule.add_mem _ hf hf'
  obtain ⟨x, hx, hxdom⟩ :=
    (dense_kpIntertwiningNormalizationRegular n hΛ).inter_nhds_nonempty
      (eventually_dominant (dominant_basePoint l))
  funext g
  change N w (flatBorelFamily P (f + f') ν) g =
    N w (flatBorelFamily P f ν) g + N w (flatBorelFamily P f' ν) g
  have hhol {v : E → ℂ} (hv : v ∈ S ω) :=
    hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w hv (isFlatBorelFamily_flatBorelFamily P v) g
  refine eqOn_of_isPreconnected_of_eventuallyEq (hhol hsum) ((hhol hf).add (hhol hf'))
    (isOpen_strip n l) (convex_strip n l).isPreconnected (mem_strip_of_dominant n hxdom) ?_ hν
  filter_upwards [eventually_dominant hxdom, (isOpen_kpIntertwiningNormalizationRegular n Λ).mem_nhds hx]
    with s hsdom hsreg
  have hint {v : E → ℂ} (hv : v ∈ S ω) :=
    (kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ μ hμ hω hl hv
      (isFlatBorelFamily_flatBorelFamily P v) hsdom g).1 w
  have hadd : flatBorelFamily P (f + f') s = flatBorelFamily P f s + flatBorelFamily P f' s := by
    funext y
    simp only [flatBorelFamily, Pi.add_apply, mul_add]
  have hi : borelIntertwiningIntegral U μ w (flatBorelFamily P (f + f') s) g =
      borelIntertwiningIntegral U μ w (flatBorelFamily P f s) g +
        borelIntertwiningIntegral U μ w (flatBorelFamily P f' s) g := by
    rw [hadd]
    simpa only [one_smul, one_mul] using
      borelIntertwiningIntegral_add_smul U μ w (hint hf) (hint hf') 1 1
  have hratio {v : E → ℂ} (hv : v ∈ S ω) :=
    hN.eq_factor_mul_integral hω hl hχ hχinv hΛ w hv (isFlatBorelFamily_flatBorelFamily P v)
      hsdom hsreg g
  simp only [Pi.add_apply, hratio hsum, hratio hf, hratio hf', hi, mul_add]

/-- Linear evaluation of a normalized flat value at a group element. The
evaluation is extended by zero as a linear functional outside the strip. -/
def IsKPNormalizedIntertwiningFamily.flatValueEval (w : Equiv.Perm (Fin r)) (g : E) (ν : V) :
    S ω →ₗ[ℂ] ℂ := by
  classical
  exact if hν : ν ∈ flatEvaluationStrip n l then
    { toFun := fun f => N w (flatBorelFamily P f.val ν) g
      map_add' := fun f f' => congrFun (hN.add_flatValue hμ hω hl hχ hχinv hΛ w f.2 f'.2 hν) g
      map_smul' := fun k f => by
        have hflat : flatBorelFamily P (k • f.val) ν = k • flatBorelFamily P f.val ν := by
          funext y
          simp only [flatBorelFamily, Pi.smul_apply, smul_eq_mul, mul_left_comm]
        change N w (flatBorelFamily P (k • f.val) ν) g = _
        rw [hflat]
        exact congrFun (hN.smul_flatValue hω hl hχ hχinv hΛ f.2
          (isFlatBorelFamily_flatBorelFamily P f.val) w k hν) g }
    else 0

@[simp]
theorem IsKPNormalizedIntertwiningFamily.flatValueEval_apply (w : Equiv.Perm (Fin r))
    (g : E) {ν : V} (hν : ν ∈ flatEvaluationStrip n l) (f : S ω) :
    hN.flatValueEval hμ hω hl hχ hχinv hΛ w g ν f = N w (flatBorelFamily P f.val ν) g := by
  simp [IsKPNormalizedIntertwiningFamily.flatValueEval, hν]

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [SequentialSpace X] [BarrelledSpace ℂ X]

/-- Pulling normalized evaluation back to a sequential barrelled space of sections with
continuous point evaluations gives local seminorm bounds throughout the strip. -/
theorem IsKPNormalizedIntertwiningFamily.hasLocalSeminormBound_flatValue
    (J : X →ₗ[ℂ] S ω) (hJ : ∀ g : E, Continuous (fun x => (J x).val g))
    (w : Equiv.Perm (Fin r)) (g : E) {ν : V} (hν : ν ∈ flatEvaluationStrip n l) :
    HasLocalSeminormBound (fun s => (hN.flatValueEval hμ hω hl hχ hχinv hΛ w g s).comp J) ν := by
  let L (s : V) := (hN.flatValueEval hμ hω hl hχ hχinv hΛ w g s).comp J
  let W := kpEisensteinConvergenceSet l ∩ {s | IsKPIntertwiningNormalizationRegular n Λ s}
  have hW : IsOpen W :=
    (isOpen_kpEisensteinConvergenceSet l).inter (isOpen_kpIntertwiningNormalizationRegular n Λ)
  have hWstrip : W ⊆ flatEvaluationStrip n l := fun _ hs => mem_strip_of_dominant n hs.1
  have hWne : W.Nonempty := by
    obtain ⟨x, hx, hxdom⟩ :=
      (dense_kpIntertwiningNormalizationRegular n hΛ).inter_nhds_nonempty
        (eventually_dominant (dominant_basePoint l))
    exact ⟨x, hxdom, hx⟩
  refine hasLocalSeminormBound_of_convex (isOpen_strip n l) (convex_strip n l)
    (L := L) (fun x => ?_) hW hWstrip hWne (fun s hs => ?_) ν hν
  · refine (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w (J x).2
      (isFlatBorelFamily_flatBorelFamily P (J x).val) g).congr fun s hs => ?_
    exact hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g hs (J x)
  · let := D.adelicTopology
    let : MeasurableSpace (Adeles K) := borel (Adeles K)
    let arg (Y : permutationInversions r w⁻¹ → Adeles K) :=
      (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ * borelUnipotentLift U (weylInversionMatrix w Y) * g
    let eval (y : E) : X →L[ℂ] ℂ :=
      ⟨(LinearMap.proj y).comp ((S ω).subtype.comp J), hJ y⟩
    let kernel (Y : permutationInversions r w⁻¹ → Adeles K) : X →L[ℂ] ℂ :=
      borelHeightCharacter s (exists_isBorelIwasawaDiagonal (P (arg Y))).choose • eval (arg Y)
    have hkernel (x : X) (Y : permutationInversions r w⁻¹ → Adeles K) :
        kernel Y x = borelIntertwiningIntegrand U w (flatBorelFamily P (J x).val s) g Y := rfl
    have hint (x : X) : Integrable (fun Y => kernel Y x) (Measure.pi fun _ => μ) := by
      simp only [hkernel]
      exact (kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ μ hμ hω
        hl (J x).2 (isFlatBorelFamily_flatBorelFamily P (J x).val) hs.1 g).1 w
    obtain ⟨_, I, hI⟩ := integrableLinearKernelContinuity (Measure.pi fun _ => μ) kernel hint
    refine (I.continuous.const_mul (kpIntertwiningNormalizationFactor n Λ w s)).congr ?_
    intro x
    change kpIntertwiningNormalizationFactor n Λ w s * I x =
      hN.flatValueEval hμ hω hl hχ hχinv hΛ w g s (J x)
    rw [hI, hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g (hWstrip hs)]
    simpa only [hkernel, borelIntertwiningIntegral] using
      (hN.eq_factor_mul_integral hω hl hχ hχinv hΛ w (J x).2
        (isFlatBorelFamily_flatBorelFamily P (J x).val) hs.1 hs.2 g).symm

include hN hμ hω hl hχ hχinv hΛ in
/-- A section that varies continuously in a sequential barrelled source space
has continuous normalized evaluations within the strip. -/
theorem IsKPNormalizedIntertwiningFamily.continuousWithinAt_flatValue
    (J : X →ₗ[ℂ] S ω) (hJ : ∀ g : E, Continuous (fun x => (J x).val g))
    (w : Equiv.Perm (Fin r)) (g : E) {ν : V} (hν : ν ∈ flatEvaluationStrip n l)
    {v : V → X} (hv : ContinuousWithinAt v (flatEvaluationStrip n l) ν) :
    ContinuousWithinAt (fun s => N w (flatBorelFamily P (J (v s)).val s) g)
      (flatEvaluationStrip n l) ν := by
  have hL := hN.hasLocalSeminormBound_flatValue hμ hω hl hχ hχinv hΛ J hJ w g hν
  have hhol := hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w (J (v ν)).2
    (isFlatBorelFamily_flatBorelFamily P (J (v ν)).val) g
  have hfixed : ContinuousWithinAt
      (fun s => hN.flatValueEval hμ hω hl hχ hχinv hΛ w g s (J (v ν)))
      (flatEvaluationStrip n l) ν := by
    refine (hhol.continuousOn ν hν).congr (fun s hs => ?_) ?_
    · exact hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g hs (J (v ν))
    · exact hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g hν (J (v ν))
  refine (hL.continuousWithinAt_apply hv hfixed).congr (fun s hs => ?_) ?_
  · exact (hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g hs (J (v s))).symm
  · exact (hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g hν (J (v ν))).symm

end Langlands.KazhdanPatterson
