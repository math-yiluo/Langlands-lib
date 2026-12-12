import Langlands.Analysis.SeveralComplex.HolomorphicIntegralOnBall
import Langlands.Covering.KazhdanPatterson.KPEisensteinSectionCompactTest
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatDerivativeContinuity
import Langlands.Covering.KazhdanPatterson.KPIntertwiningInversionHolomorphy
import Langlands.Covering.KazhdanPatterson.KPBlockSiegelHeightMoments

/-! # Convergence of an outer intertwining integral on normalized flat values -/

noncomputable section

open Filter MeasureTheory Metric NumberField Set TopologicalSpace Topology
open scoped Classical Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Analysis.SeveralComplex Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.Global.PrimitiveAdelicHeight NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "W" => Equiv.Perm (Fin r)

private abbrev sourceStrip (n : ℕ) (l : Fin r → ℝ) : Set V :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

/-- The source strip subject also to the outer inversion-root gaps at the conjugate parameter. -/
def kpNormalizedFlatOuterConvergenceSet (n : ℕ) (l : Fin r → ℝ) (a b : W) : Set V :=
  sourceStrip n l ∩ kpWeylParameter b ⁻¹'
    kpIntertwiningInversionConvergenceSet a (fun i => l (b⁻¹ i))

theorem isOpen_kpNormalizedFlatOuterConvergenceSet (n : ℕ) (l : Fin r → ℝ) (a b : W) :
    IsOpen (kpNormalizedFlatOuterConvergenceSet n l a b) :=
  (isOpen_strip n l).inter ((isOpen_kpIntertwiningInversionConvergenceSet a _).preimage
    (kpWeylParameterHomeomorph b).continuous)

theorem convex_kpNormalizedFlatOuterConvergenceSet (n : ℕ) (l : Fin r → ℝ) (a b : W) :
    Convex ℝ (kpNormalizedFlatOuterConvergenceSet n l a b) := by
  let L : V →ₗ[ℝ] V := ⟨⟨kpWeylParameter b, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact (convex_strip n l).inter ((convex_kpIntertwiningInversionConvergenceSet a _).linear_preimage L)

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {A : Type*} [CommGroup A] [Finite A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ω₀ : kpPowerCenterPreimage D c →* ℂˣ} {ε : A →* ℂˣ} {l : Fin r → ℝ}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K

variable {μ : Measure (Adeles K)}

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "ωw" => kpEisensteinWeylCharacter D c σ hσ

variable (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)
  (hω : IsKPEisensteinCharacter D c σ ε ω₀) (hl : IsKPEisensteinExponent D c ω₀ l)
  (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω₀ i j (χ i j))
  (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
  (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

/-- An outer integral of a varying normalized flat value converges and is holomorphic where
the normalized value is in the source strip and the conjugate exponent satisfies the
outer inversion-root inequalities. -/
def KPNormalizedFlatOuterHolomorphyStatement : Prop :=
  have := ‹Finite A›;
  ∀ (a b : W) {f : E → ℂ}, f ∈ S ω₀ →
    ∀ {F : V → E → ℂ}, IsFlatBorelFamily P f F →
      (∀ ν ∈ sourceStrip n l, kpNormalizedFlatSection D N b F ν ∈ S (ωw b ω₀)) →
      ∀ g : E,
        (∀ ν ∈ kpNormalizedFlatOuterConvergenceSet n l a b,
          Integrable (borelIntertwiningIntegrand U a (N b (F ν)) g)
            (Measure.pi fun _ : permutationInversions r a⁻¹ => μ)) ∧
        DifferentiableOn ℂ (fun ν => borelIntertwiningIntegral U μ a (N b (F ν)) g)
          (kpNormalizedFlatOuterConvergenceSet n l a b)

set_option maxHeartbeats 1500000 in
include hN hμ hω hl hχ hχinv hΛ in
theorem IsKPNormalizedIntertwiningFamily.flatOuterHolomorphy :
    KPNormalizedFlatOuterHolomorphyStatement (D := D) (c := c) (hOpen := hOpen)
      (hπ := hπ) (hA := hA) (hσ := hσ) (ω₀ := ω₀) (N := N) (l := l) (μ := μ) := by
  intro a b f hf F hF hsec g
  rw [hF.eq_flatBorelFamily] at hsec ⊢
  let := D.adelic_isTopologicalGroup hOpen
  let lb (i : Fin r) := l (b⁻¹ i)
  let ωb := ωw b ω₀
  have hωb := IsKPEisensteinCharacter.weyl D c σ hσ hOpen hω b
  have hlb := IsKPEisensteinExponent.weyl D c σ hσ hl b
  obtain ⟨C₀, hC₀, htest⟩ := kpEisensteinSection_compact_test D hA hOpen hπ c σ hσ
  let C : Compacts E := ⟨P ⁻¹' C₀,
    (kpNumberFieldAdelicProjection_isProperMap D hOpen hπ).isCompact_preimage hC₀⟩
  let G (ν : V) := borelIntertwiningIntegrand U a (N b (flatBorelFamily P f ν)) g
  let e (Y : permutationInversions r a⁻¹ → Adeles K) :=
    (σ (GroupScheme.GeneralLinear.permGL K a))⁻¹ * borelUnipotentLift U (weylInversionMatrix a Y) * g
  have he : Continuous e :=
    (continuous_const.mul (continuous_borelUnipotentLift_weylInversionMatrix U a)).mul continuous_const
  let m := Measure.pi fun _ : permutationInversions r a⁻¹ => μ
  have hlocal (ν₀ : V) (hν₀ : ν₀ ∈ kpNormalizedFlatOuterConvergenceSet n l a b) :
      Integrable (G ν₀) m ∧ DifferentiableAt ℂ (fun ν => ∫ Y, G ν Y ∂m) ν₀ := by
    obtain ⟨s, hs, hsball⟩ := Metric.isOpen_iff.mp (isOpen_strip n l) ν₀ hν₀.1
    obtain ⟨t, ht, htball⟩ := Metric.isOpen_iff.mp
      (isOpen_kpIntertwiningInversionConvergenceSet a lb) (kpWeylParameter b ν₀) hν₀.2
    let δ := min s t / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδs : δ < s := by
      dsimp [δ]
      linarith [min_le_left s t]
    have hδt : δ < t := by
      dsimp [δ]
      linarith [min_le_right s t]
    let Q : Compacts V := ⟨closedBall ν₀ δ, isCompact_closedBall _ _⟩
    have hQ : (Q : Set V) ⊆ sourceStrip n l := fun _ h => hsball (mem_ball.mpr
      ((mem_closedBall.mp h).trans_lt hδs))
    let φ (ν : Q) := kpNormalizedFlatSection D N b (flatBorelFamily P f) (ν : V)
    have hφ (ν : Q) : φ ν ∈ S ωb := hsec ν (hQ ν.property)
    let hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
    let d (ν : Q) := compactEnvelopingCoordinate hp (hφ ν).1.2.1 (hφ ν).1.2.2.1 1 C
    have hd : Continuous d :=
      hN.continuous_kpNormalizedFlatDerivative hμ hω hl hχ hχinv hΛ b hf Q hQ hφ 1 C
    have hdeval : Continuous (fun z : Q × C => d z.1 z.2) :=
      continuous_eval.comp ((hd.comp continuous_fst).prodMk continuous_snd)
    have hφcont : Continuous (fun z : Q × C => φ z.1 z.2) := by
      refine hdeval.congr fun z => ?_
      change envelopingDerivative P 1 (φ z.1) z.2 = φ z.1 z.2
      have hsmooth : IsArchimedeanSmooth P (φ z.1) := (hφ z.1).1.2.1
      obtain ⟨ψ, hψ⟩ := hsmooth z.2
      rw [envelopingDerivative_eq_of_slice hp.isOpenMap 1 hψ, ArchimedeanGL.envelopingAction_one]
      have hone := (mem_of_mem_nhds hψ) (1 : InfiniteAdelicGL K r) (by rw [map_one, map_one])
      simpa only [mul_one] using hone.symm
    have hflat (ν : Q) : flatBorelFamily P (φ ν) (kpWeylParameter b (ν : V)) =
        N b (flatBorelFamily P f ν) := flatBorelFamily_kpNormalizedFlatSection b _ _
    have hval : Continuous (fun z : Q × C => N b (flatBorelFamily P f z.1) z.2) := by
      have hpar : Continuous (fun z : Q × C => kpWeylParameter b (z.1 : V)) :=
        (kpWeylParameterHomeomorph b).continuous.comp (continuous_subtype_val.comp continuous_fst)
      have hproj : Continuous (fun z : Q × C => P (z.2 : E)) :=
        hp.continuous.comp (continuous_subtype_val.comp continuous_snd)
      refine ((continuous_borelIwasawaHeightCharacter.comp (hpar.prodMk hproj)).mul hφcont).congr
        fun z => ?_
      simp only [← hflat z.1, flatBorelFamily_eq_borelIwasawaHeightCharacter,
        Pi.mul_apply, Function.comp_apply]
    obtain ⟨M, hM⟩ := (isCompact_range hval.norm).bddAbove
    have hsecTw (ν : Q) : N b (flatBorelFamily P f ν) ∈
        S (kpEisensteinTwist D c (kpWeylParameter b ν) ωb) := by
      rw [← hflat ν]
      exact flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ (hφ ν) _
    have hbound (ν : Q) (x : E) : ‖N b (flatBorelFamily P f ν) x‖ ≤
        max 1 M * iwasawaWeight K r (fun i => lb i + (kpWeylParameter b ν i).re + borelRho r i)
          (P x) := by
      obtain ⟨y, hy, hxy⟩ := htest
        (IsKPEisensteinCharacter.twist D c hOpen hπ hσ hωb (kpWeylParameter b ν))
        (IsKPEisensteinExponent.twist D c hlb (kpWeylParameter b ν)) (hsecTw ν) x
      have hyM : ‖N b (flatBorelFamily P f ν) y‖ ≤ max 1 M :=
        (hM (mem_range_self (ν, (⟨y, hy⟩ : C)))).trans (le_max_right _ _)
      rw [mul_comm (max 1 M)]
      exact hxy.le.trans (mul_le_mul_of_nonneg_left hyM (iwasawaWeight_pos K r _ _).le)
    let v (k : Fin r → Bool) := borelBoxVertex (kpWeylParameter b ν₀) δ k
    let lvertex (k : Fin r → Bool) (i : Fin r) := lb i + (v k i).re
    have hv (k : Fin r → Bool) : v k ∈ kpIntertwiningInversionConvergenceSet a lb :=
      htball (mem_ball.mpr ((dist_borelBoxVertex_le _ hδ.le k).trans_lt hδt))
    let B (k : Fin r → Bool) (Y : permutationInversions r a⁻¹ → Adeles K) :=
      ‖borelIntertwiningIntegrand (UnipotentLiftFamily.identity K r) a
        (kpEisensteinSphericalWeight (lvertex k)) (P g) Y‖
    have hB (k : Fin r → Bool) : Integrable (B k) m :=
      (integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight_of_inversions
        μ hμ a (lvertex k) (hv k) (P g)).norm
    have hB_eq (k : Fin r → Bool) (Y : permutationInversions r a⁻¹ → Adeles K) :
        B k Y = iwasawaWeight K r (fun i => lvertex k i + borelRho r i) (P (e Y)) := by
      have hlinear : borelUnipotentLift (UnipotentLiftFamily.identity K r)
          (weylInversionMatrix a Y) = (borelMatrixUpperUnipotent (weylInversionMatrix a Y)).val :=
        map_borelUnipotentLift (UnipotentLiftFamily.identity K r) (weylInversionMatrix a Y)
      simp only [B, e, borelIntertwiningIntegrand, map_mul, map_inv, hσ,
        map_borelUnipotentLift, hlinear,
        kpEisensteinSphericalWeight, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (iwasawaWeight_pos K r _ _).le]
    let J (Y : permutationInversions r a⁻¹ → Adeles K) := max 1 M * ∑ k : Fin r → Bool, B k Y
    have hJ : Integrable J m := (integrable_finsetSum _ fun k _ => hB k).const_mul _
    have hdom (ν : V) (hν : ν ∈ ball ν₀ δ) :
        AEStronglyMeasurable (G ν) m ∧ ∀ Y, ‖G ν Y‖ ≤ J Y := by
      let q : Q := ⟨ν, ball_subset_closedBall hν⟩
      have hcont : Continuous (N b (flatBorelFamily P f ν)) := (hsecTw q).1.1
      refine ⟨(hcont.comp he).aestronglyMeasurable, fun Y => ?_⟩
      change ‖N b (flatBorelFamily P f ν) (e Y)‖ ≤ J Y
      refine (hbound q (e Y)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simp only [hB_eq, lvertex, v, re_borelBoxVertex]
      have hshift (i : Fin r) :
          |(lb i + (kpWeylParameter b ν i).re + borelRho r i) -
            (lb i + (kpWeylParameter b ν₀ i).re + borelRho r i)| ≤ δ := by
        convert abs_re_sub_le_of_mem_ball hν (b⁻¹ i) using 2
        simp only [kpWeylParameter]
        ring
      convert iwasawaWeight_le_sum_vertices _ hshift (P (e Y)) using 1
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      funext i
      ring
    have hcenter := hdom ν₀ (mem_ball_self hδ)
    refine ⟨hJ.mono' hcenter.1 (ae_of_all _ hcenter.2), ?_⟩
    exact differentiableAt_integral_of_integrable_bound_on_ball m G hδ
      (fun Y => (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ b hf
        (isFlatBorelFamily_flatBorelFamily P f) (e Y)).mono
          (fun _ h => hQ (ball_subset_closedBall h))) hJ hdom
  exact ⟨fun ν hν => (hlocal ν hν).1, fun ν hν => (hlocal ν hν).2.differentiableWithinAt⟩

end Langlands.KazhdanPatterson
