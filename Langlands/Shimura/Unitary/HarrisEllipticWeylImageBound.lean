import Langlands.BaseChange.WeylDiscriminantRegularity
import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.Shimura.Unitary.HarrisCartanCoordinateIntegration
import Langlands.Shimura.Unitary.HarrisCartanTangentRank
import Langlands.Shimura.Unitary.HarrisEllipticCartanGauge
import Batteries.Tactic.OpenPrivate

/-! # The Weyl image inequality for bounded elliptic Cartan parameters -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.BaseChange Langlands.JacquetLanglands
open private secondCountableTopology_harrisBallGroup from Langlands.Shimura.Unitary.HarrisBallTrivialization

/-- A finite cover of a product set bounds the integral on its first factor. -/
theorem setLIntegral_mul_measure_le_sum_of_prod_cover {X Y K : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype K]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    (s : Set X) (b : Set Y) (u : K → Set (X × Y)) (h : s ×ˢ b ⊆ ⋃ k, u k)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in s, f x ∂μ) * ν b ≤ ∑ k, ∫⁻ z in u k, f z.1 ∂μ.prod ν := by
  have hprod : (∫⁻ z in s ×ˢ b, f z.1 ∂μ.prod ν) =
      (∫⁻ x in s, f x ∂μ) * ν b := by
    rw [← Measure.prod_restrict]
    have heq : (fun z : X × Y => f z.1) = fun z => f z.1 * (fun _ : Y => (1 : ℝ≥0∞)) z.2 := by
      funext z
      exact (mul_one _).symm
    rw [heq, lintegral_prod_mul hf.aemeasurable measurable_const.aemeasurable]
    simp
  rw [← hprod, ← tsum_fintype (L := SummationFilter.unconditional K)]
  exact (lintegral_mono_set h).trans (lintegral_iUnion_le u (fun z => f z.1))

section RegularLocus

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}

/-- The locus where the characteristic polynomial is separable at each real place. -/
def harrisUnitaryRegularSet (n : ℕ) (I : Type) [DecidableEq I] (d : I) :
    Set (HarrisUnitaryGroup n I d) :=
  {t | ∀ j, IsRegularSemisimple (harrisUnitaryComponentUnit t j)}

/-- Evaluation at a real place is continuous as a map to invertible matrices. -/
theorem continuous_harrisUnitaryComponentUnit (j : I) :
    Continuous (fun t : HarrisUnitaryGroup n I d => harrisUnitaryComponentUnit t j) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact (continuous_apply j).comp (Units.continuous_val.comp continuous_subtype_val)
  · exact (continuous_apply j).comp (Units.continuous_coe_inv.comp continuous_subtype_val)

variable [Fintype I]

/-- The placewise regular locus is the intersection of the nonvanishing loci
of finitely many continuous Weyl discriminants. -/
theorem isOpen_harrisUnitaryRegularSet : IsOpen (harrisUnitaryRegularSet n I d) := by
  have heq : harrisUnitaryRegularSet n I d =
      ⋂ j, {t : HarrisUnitaryGroup n I d | weylDiscriminant (harrisUnitaryComponentUnit t j) ≠ 0} := by
    ext t
    simp only [harrisUnitaryRegularSet, mem_ofPred_eq, mem_iInter, IsRegularSemisimple]
    refine forall_congr' fun j => ?_
    rw [complexWeylDiscriminantRegularity,
      Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic _).ne_zero
        (IsAlgClosed.splits _)]
  rw [heq]
  exact isOpen_iInter_of_finite fun j => isOpen_ne_fun
    (continuous_weylDiscriminant.comp (continuous_harrisUnitaryComponentUnit j)) continuous_const

end RegularLocus

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "n" => (r + 1)
local notation "E" => (I → Fin n → ℝ)
local notation "G" => HarrisUnitaryGroup n I d
local notation "τ" => harrisEllipticCartan n I d
local notation "K" => (I → Fin n → Fin n)
local notation "B" => harrisCartanAngleBox n I
/-- A bounded open family of angles containing representatives in `[-π, π]`. -/
def harrisEllipticRegularParameters (r : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I) :
    Set (I → Fin (r + 1) → ℝ) :=
  {a | ∀ j i, a j i ∈ Ioo (-(2 * Real.pi)) (2 * Real.pi)} ∩
    harrisEllipticCartan (r + 1) I d ⁻¹' harrisUnitaryRegularSet (r + 1) I d

/-- The conjugacy image of the bounded regular angular family. -/
def harrisEllipticRegularImage (r : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I) :
    Set (HarrisUnitaryGroup (r + 1) I d) :=
  (fun x : HarrisUnitaryGroup (r + 1) I d × (I → Fin (r + 1) → ℝ) =>
    x.1⁻¹ * harrisEllipticCartan (r + 1) I d x.2 * x.1) ''
      (univ ×ˢ harrisEllipticRegularParameters r I d)

private theorem isOpen_harrisEllipticRegularParameters :
    IsOpen (harrisEllipticRegularParameters r I d) := by
  have h : {a : E | ∀ j i, a j i ∈ Ioo (-(2 * Real.pi)) (2 * Real.pi)} =
      ⋂ j, ⋂ i, (fun a : E => a j i) ⁻¹' Ioo (-(2 * Real.pi)) (2 * Real.pi) := by
    ext a
    simp
  unfold harrisEllipticRegularParameters
  rw [h]
  refine (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i => ?_).inter
    (isOpen_harrisUnitaryRegularSet.preimage continuous_harrisEllipticCartan)
  exact isOpen_Ioo.preimage ((continuous_apply i).comp (continuous_apply j))

omit [DecidableEq I] in
/-- The phase box used to select row pivots has positive volume. -/
theorem harrisCartanAngleBox_volume_pos : 0 < (volume : Measure E) B := by
  have h : B = ⋂ j, ⋂ i, (fun a : E => a j i) ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    ext a
    simp [harrisCartanAngleBox]
  have ho : IsOpen B := by
    rw [h]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage ((continuous_apply i).comp (continuous_apply j))
  refine ho.measure_pos volume ⟨0, fun _ _ => ?_⟩
  change (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem harrisEllipticCartan_commute (a θ : E) : Commute (τ θ) (τ a) := by
  show τ θ * τ a = τ a * τ θ
  rw [← harrisEllipticCartan_add, ← harrisEllipticCartan_add, add_comm θ a]

private theorem elliptic_image_cover :
    harrisEllipticRegularImage r I d ×ˢ B ⊆
      ⋃ k : K, harrisAugmentedConjugation τ (harrisEllipticPivotAngles k) ''
        (harrisEllipticPivotDomain k ×ˢ harrisEllipticRegularParameters r I d) := by
  rintro ⟨y, b⟩ ⟨⟨⟨g, a⟩, ⟨-, ha⟩, hga⟩, hb⟩
  obtain ⟨k, θ, hp, hθ⟩ := harrisEllipticPivotCoverage g b hb
  refine mem_iUnion.mpr ⟨k, ⟨(τ θ * g, a), ⟨hp, ha⟩, Prod.ext ?_ hθ⟩⟩
  change (τ θ * g)⁻¹ * τ a * (τ θ * g) = y
  change g⁻¹ * τ a * g = y at hga
  rw [← hga]
  calc
    _ = g⁻¹ * ((τ θ)⁻¹ * (τ a * τ θ)) * g := by group
    _ = _ := by rw [← (harrisEllipticCartan_commute a θ).eq, inv_mul_cancel_left]

variable [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)]

/-- The Haar integral on the elliptic conjugacy image, multiplied by the gauge
box volume, is at most the finite-patch multiple of the weighted source integral. -/
def HarrisEllipticWeylImageBoundStatement : Prop :=
  have := ‹BorelSpace (HarrisUnitaryGroup (r + 1) I d)›;
  ∀ (μ : Measure G), μ.IsHaarMeasure → ∀ (f : G → ℝ≥0∞), Measurable f →
    (∫⁻ y in harrisEllipticRegularImage r I d, f y ∂μ) * (volume : Measure E) B ≤
      (Fintype.card K : ℝ≥0∞) * ∫⁻ x in univ ×ˢ harrisEllipticRegularParameters r I d,
        ENNReal.ofReal (harrisUnitaryAbsoluteDiscriminant (τ x.2)) *
          f (x.1⁻¹ * τ x.2 * x.1) ∂μ.prod volume

theorem harrisEllipticWeylImageBound : HarrisEllipticWeylImageBoundStatement (r := r) (I := I) (d := d) := by
  intro μ hμ f hf
  let : μ.IsHaarMeasure := hμ
  let : SecondCountableTopology G := secondCountableTopology_harrisBallGroup
  let : LocallyCompactSpace G := locallyCompactSpace_harrisUnitaryGroup
  let P := harrisEllipticRegularParameters r I d
  let U₀ := harrisEllipticCartanLie n I d
  let U := U₀.toContinuousLinearMap
  let s (k : K) := harrisEllipticPivotDomain (d := d) k ×ˢ P
  let A (k : K) := harrisAugmentedConjugation τ (harrisEllipticPivotAngles k)
  let W (x : G × E) := ENNReal.ofReal (harrisUnitaryAbsoluteDiscriminant (τ x.2)) *
    f (x.1⁻¹ * τ x.2 * x.1)
  have hk (k : K) : (∫⁻ z in A k '' s k, f z.1 ∂μ.prod volume) ≤
      ∫⁻ x in univ ×ˢ P, W x ∂μ.prod volume := by
    have hs : IsOpen (s k) := (isOpen_harrisEllipticPivotDomain k).prod
      isOpen_harrisEllipticRegularParameters
    have hcont : ContinuousOn (A k) (s k) := by
      have hc : Continuous (fun x : G × E => x.1⁻¹ * τ x.2 * x.1) :=
        (continuous_fst.inv.mul (continuous_harrisEllipticCartan.comp continuous_snd)).mul continuous_fst
      exact hc.continuousOn.prodMk ((continuousOn_harrisEllipticPivotAngles k).comp
        continuous_fst.continuousOn (fun _ hx => hx.1))
    have hreg (x : G × E) (hx : x ∈ s k) (j : I) :
        IsRegularSemisimple (harrisUnitaryComponentUnit (τ x.2) j) := hx.2.2 j
    have hdim : Module.finrank ℝ E = Fintype.card I * n := by
      rw [Module.finrank_pi_fintype]
      simp
    refine (harrisCartanCoordinateIntegration μ hμ τ U (harrisEllipticPivotAngles k) (s k)
      hs hcont (fun a δ => harrisEllipticCartan_add δ a) harrisEllipticCartan_commute hreg
      ?_ ?_ (f ∘ Prod.fst) (hf.comp measurable_fst)).trans (lintegral_mono_set ?_)
    · intro x hx
      apply exists_harrisConjugateCartanTangentEquiv x.1 (τ x.2) U₀
        harrisEllipticCartanLie_injective hdim (harrisEllipticCartan_commute_lie x.2)
      intro j
      rw [harrisUnitaryComponentUnit_inv, harrisUnitaryComponentUnit_mul, harrisUnitaryComponentUnit_mul,
        harrisUnitaryComponentUnit_inv]
      exact isRegularSemisimple_inv ((isRegularSemisimple_conj_iff _ _).mpr (hreg x hx j))
    · intro x hx
      exact ⟨_, (differentiableAt_harrisEllipticPivotAngles_cayley k x.1 hx.1).hasFDerivAt,
        eventually_harrisEllipticPivotAngles_add k x.1 hx.1⟩
    · exact fun _ hx => ⟨mem_univ _, hx.2⟩
  refine (setLIntegral_mul_measure_le_sum_of_prod_cover μ volume _ B (fun k => A k '' s k)
    elliptic_image_cover f hf).trans ?_
  calc
    _ ≤ ∑ _k : K, ∫⁻ x in univ ×ˢ P, W x ∂μ.prod volume := Finset.sum_le_sum fun k _ => hk k
    _ = _ := by simp [nsmul_eq_mul, P, W]

end Langlands.Shimura
