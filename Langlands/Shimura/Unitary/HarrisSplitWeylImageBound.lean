import Langlands.Shimura.Unitary.HarrisEllipticWeylImageBound
import Langlands.Shimura.Unitary.HarrisSplitCartanGauge
import Batteries.Tactic.OpenPrivate

/-! # The Weyl image inequality for the Harris split Cartan -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.BaseChange Langlands.JacquetLanglands
open private secondCountableTopology_harrisBallGroup from Langlands.Shimura.Unitary.HarrisBallTrivialization

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "N" => (r + 2)
local notation "E" => (I → Fin N → ℝ)
local notation "G" => HarrisUnitaryGroup N I d
local notation "τ" => harrisSplitCartan r I d
local notation "K" => (I → Fin N → Fin N)
local notation "B" => harrisSplitGaugeBox (r := r) (d := d)

variable (r I d) in
/-- The regular split Cartan parameters with positive split coordinate and
bounded angular coordinates. -/
def harrisSplitRegularParameters : Set E :=
  {a | ∀ j i, a j i ∈ if j = d ∧ i = 0 then Ioi (0 : ℝ) else Ioo (-(2 * Real.pi)) (2 * Real.pi)} ∩
    τ ⁻¹' harrisUnitaryRegularSet N I d

variable (r I d) in
/-- The conjugacy image of the regular split parameters. -/
def harrisSplitRegularImage : Set G :=
  (fun x : G × E => x.1⁻¹ * τ x.2 * x.1) '' (univ ×ˢ harrisSplitRegularParameters r I d)

/-- Restrict conjugators to a unit interval in logarithmic height. -/
def harrisSplitConjugatorWindow : Set G := harrisSplitLogHeight ⁻¹' Ioo (0 : ℝ) 1

theorem isOpen_harrisSplitConjugatorWindow : IsOpen (harrisSplitConjugatorWindow (r := r) (I := I) (d := d)) :=
  isOpen_Ioo.preimage continuous_harrisSplitLogHeight

theorem isOpen_harrisSplitRegularParameters : IsOpen (harrisSplitRegularParameters r I d) := by
  let target (j : I) (i : Fin N) :=
    if j = d ∧ i = 0 then Ioi (0 : ℝ) else Ioo (-(2 * Real.pi)) (2 * Real.pi)
  have he : {a : E | ∀ j i, a j i ∈ target j i} =
      ⋂ j, ⋂ i, (fun a : E => a j i) ⁻¹' target j i := by
    ext a
    simp
  change IsOpen ({a : E | ∀ j i, a j i ∈ target j i} ∩ τ ⁻¹' harrisUnitaryRegularSet N I d)
  rw [he]
  refine (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i => ?_).inter
    (isOpen_harrisUnitaryRegularSet.preimage continuous_harrisSplitCartan)
  have ht : IsOpen (target j i) := by
    unfold target
    split
    · exact isOpen_Ioi
    · exact isOpen_Ioo
  exact ht.preimage ((continuous_apply i).comp (continuous_apply j))

private theorem harrisSplitCartan_commute (a θ : E) : Commute (τ θ) (τ a) := by
  show τ θ * τ a = τ a * τ θ
  rw [← harrisSplitCartan_add, ← harrisSplitCartan_add, add_comm θ a]

private def splitGaugeSource (k : K) : Set (G × E) :=
  (harrisSplitPivotDomain k ∩ harrisSplitConjugatorWindow) ×ˢ harrisSplitRegularParameters r I d

private theorem split_image_cover :
    harrisSplitRegularImage r I d ×ˢ B ⊆
      ⋃ k : K, harrisAugmentedConjugation τ (harrisSplitPivotGauge k) '' splitGaugeSource (d := d) k := by
  rintro ⟨y, b⟩ ⟨⟨⟨g, a⟩, ⟨-, ha⟩, hga⟩, hb⟩
  obtain ⟨k, θ, hp, hθ⟩ := harrisSplitPivotCoverage g b hb
  have hw : τ θ * g ∈ harrisSplitConjugatorWindow := by
    have he := congrFun (congrFun hθ d) (0 : Fin N)
    have hb' : b d (0 : Fin N) ∈ Ioo (0 : ℝ) 1 := by
      simpa using hb d (0 : Fin N)
    change harrisSplitLogHeight (τ θ * g) ∈ Ioo (0 : ℝ) 1
    rw [show harrisSplitLogHeight (τ θ * g) = b d 0 by simpa [harrisSplitPivotGauge] using he]
    exact hb'
  refine mem_iUnion.mpr ⟨k, ⟨(τ θ * g, a), ⟨⟨hp, hw⟩, ha⟩, Prod.ext ?_ hθ⟩⟩
  change (τ θ * g)⁻¹ * τ a * (τ θ * g) = y
  change g⁻¹ * τ a * g = y at hga
  rw [← hga]
  calc
    _ = g⁻¹ * ((τ θ)⁻¹ * (τ a * τ θ)) * g := by group
    _ = _ := by rw [← (harrisSplitCartan_commute a θ).eq, inv_mul_cancel_left]

variable [MeasurableSpace (HarrisUnitaryGroup (r + 2) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 2) I d)]

/-- The Haar integral on the regular split conjugacy image, multiplied by the gauge
box volume, is bounded by the Weyl-weighted source integral on the unit height window. -/
def HarrisSplitWeylImageBoundStatement : Prop :=
  have := ‹BorelSpace (HarrisUnitaryGroup (r + 2) I d)›;
  ∀ (μ : Measure G), μ.IsHaarMeasure → ∀ (f : G → ℝ≥0∞), Measurable f →
    (∫⁻ y in harrisSplitRegularImage r I d, f y ∂μ) * (volume : Measure E) B ≤
      (Fintype.card K : ℝ≥0∞) * ∫⁻ x in harrisSplitConjugatorWindow ×ˢ harrisSplitRegularParameters r I d,
        ENNReal.ofReal (harrisUnitaryAbsoluteDiscriminant (τ x.2)) *
          f (x.1⁻¹ * τ x.2 * x.1) ∂μ.prod volume

theorem harrisSplitWeylImageBound : HarrisSplitWeylImageBoundStatement (r := r) (I := I) (d := d) := by
  intro μ hμ f hf
  let : μ.IsHaarMeasure := hμ
  let : SecondCountableTopology G := secondCountableTopology_harrisBallGroup
  let : LocallyCompactSpace G := locallyCompactSpace_harrisUnitaryGroup
  let P := harrisSplitRegularParameters r I d
  let U₀ := harrisSplitCartanLie r I d
  let U := U₀.toContinuousLinearMap
  let s := splitGaugeSource (d := d) (r := r)
  let A (k : K) := harrisAugmentedConjugation τ (harrisSplitPivotGauge k)
  let W (x : G × E) := ENNReal.ofReal (harrisUnitaryAbsoluteDiscriminant (τ x.2)) *
    f (x.1⁻¹ * τ x.2 * x.1)
  have hk (k : K) : (∫⁻ z in A k '' s k, f z.1 ∂μ.prod volume) ≤
      ∫⁻ x in harrisSplitConjugatorWindow ×ˢ P, W x ∂μ.prod volume := by
    have hs : IsOpen (s k) := ((isOpen_harrisSplitPivotDomain k).inter
      isOpen_harrisSplitConjugatorWindow).prod isOpen_harrisSplitRegularParameters
    have hcont : ContinuousOn (A k) (s k) := by
      have hc : Continuous (fun x : G × E => x.1⁻¹ * τ x.2 * x.1) :=
        (continuous_fst.inv.mul (continuous_harrisSplitCartan.comp continuous_snd)).mul continuous_fst
      exact hc.continuousOn.prodMk ((continuousOn_harrisSplitPivotGauge k).comp
        continuous_fst.continuousOn (fun _ hx => hx.1.1))
    have hreg (x : G × E) (hx : x ∈ s k) (j : I) :
        IsRegularSemisimple (harrisUnitaryComponentUnit (τ x.2) j) := hx.2.2 j
    have hdim : Module.finrank ℝ E = Fintype.card I * N := by
      rw [Module.finrank_pi_fintype]
      simp
    refine (harrisCartanCoordinateIntegration μ hμ τ U (harrisSplitPivotGauge k) (s k)
      hs hcont (fun a δ => harrisSplitCartan_add δ a) harrisSplitCartan_commute hreg
      ?_ ?_ (f ∘ Prod.fst) (hf.comp measurable_fst)).trans (lintegral_mono_set ?_)
    · intro x hx
      apply exists_harrisConjugateCartanTangentEquiv x.1 (τ x.2) U₀
        harrisSplitCartanLie_injective hdim (harrisSplitCartan_commute_lie x.2)
      intro j
      rw [harrisUnitaryComponentUnit_inv, harrisUnitaryComponentUnit_mul, harrisUnitaryComponentUnit_mul,
        harrisUnitaryComponentUnit_inv]
      exact isRegularSemisimple_inv ((isRegularSemisimple_conj_iff _ _).mpr (hreg x hx j))
    · intro x hx
      exact ⟨_, (differentiableAt_harrisSplitPivotGauge_cayley k x.1 hx.1.1).hasFDerivAt,
        eventually_harrisSplitPivotGauge_add k x.1 hx.1.1⟩
    · exact fun _ hx => ⟨hx.1.2, hx.2⟩
  refine (setLIntegral_mul_measure_le_sum_of_prod_cover μ volume _ B (fun k => A k '' s k)
    split_image_cover f hf).trans ?_
  calc
    _ ≤ ∑ _k : K, ∫⁻ x in harrisSplitConjugatorWindow ×ˢ P, W x ∂μ.prod volume :=
      Finset.sum_le_sum fun k _ => hk k
    _ = _ := by simp [nsmul_eq_mul, P, W]

end Langlands.Shimura
