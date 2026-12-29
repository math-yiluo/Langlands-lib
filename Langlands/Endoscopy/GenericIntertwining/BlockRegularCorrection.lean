import Langlands.Endoscopy.GenericIntertwining.BlockFlatExpansion

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining.BlockLine.Operators
open GeneralLinear NormalizedIntertwining BlockModels HarmonicAnalysis RankinSelberg
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance correctionCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}
    (X : Operators.{u,v} ν w π)
local notation "Q₀" => blockTarget F B w
local notation "τ" => leviAction F B π

/-- Shifted dual reciprocal polynomials, evaluated at the reflected differences. -/
def dualShift (s : Fin B.length → ℂ) : ℂ := normalizingNumerator T₀ w X.D (-s)

/-- The regular correction multiplier. The unshifted polynomials and all
monomial factors have disappeared. -/
def correction (s : Fin B.length → ℂ) : ℂ := normalizingNumerator T₀ w X.L s / X.dualShift s

/-- Continue the gamma-scaled integral by means of the normalized family. -/
def regularDirect (s : Fin B.length → ℂ) :
    ((standard F B).ind (τ s)).IntertwiningMap ((Q₀).toParabolic.ind (τ s)) :=
  X.correction s • commonEntry X.R s

theorem gammaProduct_eq (s : Fin B.length → ℂ) :
    X.gammaProduct s = normalizingDenominator T₀ w X.L X.e s / X.dualShift s := by
  unfold gammaProduct dualShift normalizingDenominator normalizingNumerator
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro a _
  simp only [pairGamma, polynomialGammaExpression, Pi.neg_apply, div_eq_mul_inv, inv_inv]
  rw [show (1 : ℂ) + -s a.1 - -s a.2 = 1 - (s a.1 - s a.2) by ring]
  ac_rfl

@[simp] theorem correction_zero : X.correction 0 = X.residual := by
  unfold correction dualShift normalizingNumerator residual
  rw [← Finset.prod_div_distrib]
  simp only [neg_zero, Pi.zero_apply, add_zero, sub_zero, blockRatio, TwoBlock.reciprocal]

theorem dualShift_ne_zero
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ (T₀).IsTempered (π i).representation) :
    X.dualShift 0 ≠ 0 := by
  obtain ⟨P, hP⟩ := PairTable.exists_of_tempered.{u,v} ν (π := π) hπ
  unfold dualShift normalizingNumerator
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  rw [(X.dual a ha).unique (PairTable.swap (hP.pair a.2 a.1))]
  simp only [neg_zero, Pi.zero_apply, add_zero, sub_zero]
  exact hP.shifted _ _

theorem correction_analytic
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ (T₀).IsTempered (π i).representation) :
    AnalyticAt ℂ X.correction 0 := by
  have hd : AnalyticAt ℂ X.dualShift 0 :=
    (isEntire_normalizingNumerator T₀ w X.D _ (Set.mem_univ _)).comp
      (f := fun s : Fin B.length → ℂ => -s) analyticAt_id.neg
  exact (isEntire_normalizingNumerator T₀ w X.L _ (Set.mem_univ _)).div hd (X.dualShift_ne_zero hπ)

private theorem cleared_smul {V : Type*} [AddCommGroup V] [Module ℂ V] {a b c d q : ℂ}
    {x y : V} (h : (a * c) • y = (d * b) • x) (hc : c ≠ 0) (hd : d ≠ 0) :
    (b / q) • (c⁻¹ • x) = (a / q) • (d⁻¹ • y) := by
  calc
    _ = (q⁻¹ * c⁻¹ * d⁻¹) • ((d * b) • x) := by
      rw [smul_smul, smul_smul, mul_assoc _ d⁻¹, ← mul_assoc d⁻¹, inv_mul_cancel₀ hd, one_mul,
        div_eq_mul_inv]
      congr 1
      ac_rfl
    _ = _ := by
      rw [← h, smul_smul, smul_smul, div_eq_mul_inv]
      congr 1
      calc
        _ = (a * q⁻¹ * d⁻¹) * (c⁻¹ * c) := by ac_rfl
        _ = _ := by rw [inv_mul_cancel₀ hc, mul_one]

private theorem transport_smul {V W U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    {G : Type*} [Monoid G] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {J R : ρ.IntertwiningMap σ} {a b : ℂ} (h : a • J = b • R) (l : W →ₗ[ℂ] U) (g : V) :
    a • l (J g) = b • l (R g) := by
  rw [← map_smul l a, ← map_smul l b]
  exact congrArg l (congrArg (fun M : ρ.IntertwiningMap σ => M g) h)

/-- Clearing the two presentation denominators suffices. No cancellation
of a potentially vanishing unshifted factor is required. -/
theorem balancedDirect_eq {s : Fin B.length → ℂ} (hj : X.J.IsRegularAt s)
    (hr : X.R.IsRegularAt s) : X.balancedDirect s = X.regularDirect s := by
  have he : X.gammaProduct s • X.J.value s = X.correction s • X.R.value s := by
    rw [gammaProduct_eq, correction]
    exact cleared_smul (X.presentation.cleared s) hj hr
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
  let g := (source F B π s).symm f
  exact transport_smul he (fromPermuted π w s) g

theorem balancedDirect_dense :
    ∃ O : Set (Fin B.length → ℂ), IsOpen O ∧ Dense O ∧
      ∀ s ∈ O, X.balancedDirect s = X.regularDirect s := by
  have hj := isOpen_dense_regular X.J id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have hr := isOpen_dense_regular X.R id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have h := isOpen_dense_inter hj hr
  exact ⟨_, h.1, h.2, fun _ hs => X.balancedDirect_eq hs.1 hs.2⟩

theorem balancedDirect_on_line {d : Fin B.length → ℂ} (hd : Positive w d) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), X.balancedDirect (parameter d z) = X.regularDirect (parameter d z) := by
  obtain ⟨c, hc⟩ := X.presentation.integral
  obtain ⟨t, ht⟩ := (hd.eventually c).exists
  have hj := regular_germ (d := d) X.J ⟨t, (hc _ ht).1⟩
  have h0 : parameter d 0 = 0 := funext fun i => mul_zero (d i)
  have hr := regular_germ (d := d) X.R ⟨0, h0.symm ▸ X.presentation.regular⟩
  filter_upwards [hj, hr] with z hz hz' using X.balancedDirect_eq hz hz'

theorem regularDirect_zero : X.regularDirect 0 =
    (forwardTransport F B w).entry (operator F B w π 0 X.jacquetValue) := by
  rw [regularDirect, correction_zero, jacquetValue]
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
  exact (map_smul (fromPermuted π w 0) X.residual (X.R.value 0 ((source F B π 0).symm f))).symm

end Langlands.Endoscopy.GenericIntertwining.BlockLine.Operators
