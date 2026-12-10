import Langlands.Representation.RealReductive.UnitaryLieBoostTraceHaar
import Langlands.Representation.RealReductive.UnitaryLieChamberCutoffDilation

/-!
# Vandermonde cancellation in boost coordinates

On the angle cone determined by the signature, each cross-block gap in
the Vandermonde cancels the denominator of its radial density. The
remaining gap factors are exactly the roots of the compact subgroup.
-/

open Langlands.Shimura Matrix MeasureTheory Set
open scoped BigOperators ContDiff NNReal

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {n : ℕ} (p : ι → ℕ)

local notation "A" => ProductMatrices ι n
local notation "Angles" => TorusAngles ι n
local notation "Roots" => ι × Fin n × Fin n
local notation "AllRoots" => collisionRoots ι n (0 : Angles)
local notation "G" => productUnitaryGroup ι n p
local notation "Pos" i:max => Fin (min n (p i))
local notation "Neg" i:max => Fin (n - min n (p i))
local notation "Pairs" i:max => Pos i × Neg i
local notation "Split" i:max => signatureSplitFinEquiv n (p i)

private local instance (k : ℕ) : MeasurableSpace (unitaryGroup (Fin k) ℂ) := borel _
private local instance (k : ℕ) : BorelSpace (unitaryGroup (Fin k) ℂ) := ⟨rfl⟩
private local instance (k : ℕ) : SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))
private local instance (k : ℕ) : SecondCountableTopology (unitaryGroup (Fin k) ℂ) :=
  TopologicalSpace.Subtype.secondCountableTopology _

private def IsCrossRoot (r : Roots) : Prop := r.2.1.val < p r.1 ∧ p r.1 ≤ r.2.2.val

private instance (r : Roots) : Decidable (IsCrossRoot p r) :=
  inferInstanceAs (Decidable (r.2.1.val < p r.1 ∧ p r.1 ≤ r.2.2.val))

/-- The positive roots with both indices of the same signature. -/
def unitaryLieCompactRoots : Finset Roots :=
  (AllRoots).filter (fun r => ¬ IsCrossRoot p r)

theorem mem_unitaryLieCompactRoots (r : Roots) :
    r ∈ unitaryLieCompactRoots (n := n) p ↔
      r.2.1 < r.2.2 ∧ (r.2.1.val < p r.1 ↔ r.2.2.val < p r.1) := by
  simp only [unitaryLieCompactRoots, collisionRoots, Finset.mem_filter, Finset.mem_univ,
    true_and, Pi.zero_apply, and_true, IsCrossRoot]
  change (r.2.1.val < r.2.2.val ∧ ¬ (r.2.1.val < p r.1 ∧ p r.1 ≤ r.2.2.val)) ↔ _
  omega

/-- The positive roots from a positive index to a negative index. -/
def unitaryLieCrossRoots : Finset Roots :=
  (AllRoots).filter (IsCrossRoot p)

theorem mem_unitaryLieCrossRoots (r : Roots) :
    r ∈ unitaryLieCrossRoots (n := n) p ↔ r.2.1.val < p r.1 ∧ p r.1 ≤ r.2.2.val := by
  simp only [unitaryLieCrossRoots, collisionRoots, Finset.mem_filter, Finset.mem_univ,
    true_and, Pi.zero_apply, and_true, IsCrossRoot]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  change r.2.1.val < r.2.2.val
  exact lt_of_lt_of_le h.1 h.2

/-- The real angle difference associated with a root. -/
def unitaryLieRootGap (r : Roots) : Angles →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × Fin n => ℝ) (r.1, r.2.1) -
    ContinuousLinearMap.proj (r.1, r.2.2)

omit [Fintype ι] in
@[simp]
theorem unitaryLieRootGap_apply (r : Roots) (θ : Angles) :
    unitaryLieRootGap r θ = θ (r.1, r.2.1) - θ (r.1, r.2.2) := rfl

/-- The product of the real angle differences over the compact roots. -/
def unitaryLieCompactRootProduct (θ : Angles) : ℝ :=
  ∏ r ∈ unitaryLieCompactRoots (n := n) p, unitaryLieRootGap r θ

theorem contDiff_unitaryLieCompactRootProduct :
    ContDiff ℝ ∞ (unitaryLieCompactRootProduct p : Angles → ℝ) :=
  contDiff_prod fun r _ => (unitaryLieRootGap r).contDiff

omit [Fintype ι] in
private def crossRootEmbedding : (Σ i, Pairs i) ↪ Roots where
  toFun j := (j.1, (Split j.1) (Sum.inl j.2.1), (Split j.1) (Sum.inr j.2.2))
  inj' := by
    rintro ⟨i, a, b⟩ ⟨j, c, d⟩ h
    change (i, (Split i) (Sum.inl a), (Split i) (Sum.inr b)) =
      (j, (Split j) (Sum.inl c), (Split j) (Sum.inr d)) at h
    obtain rfl : i = j := congrArg Prod.fst h
    obtain rfl : a = c :=
      Sum.inl.inj ((Split i).injective (congrArg (fun r : Roots => r.2.1) h))
    obtain rfl : b = d :=
      Sum.inr.inj ((Split i).injective (congrArg (fun r : Roots => r.2.2) h))
    rfl

private theorem crossRoots_eq_map :
    unitaryLieCrossRoots (n := n) p = Finset.univ.map (crossRootEmbedding p) := by
  ext r
  rcases r with ⟨i, a, b⟩
  refine ⟨?_, ?_⟩
  · intro h
    have hab := (Finset.mem_filter.mp h).2
    have ha : a.val < p i := hab.1
    have hb : p i ≤ b.val := hab.2
    apply Finset.mem_map.mpr
    rcases he : (Split i).symm a with u | v
    · have hpos : (Split i) (Sum.inl u) = a := ((Split i).symm_apply_eq.mp he).symm
      rcases hf : (Split i).symm b with w | z
      · have hb' : (Split i) (Sum.inl w) = b := ((Split i).symm_apply_eq.mp hf).symm
        exact (not_lt_of_ge hb (hb' ▸ signatureSplitFinEquiv_inl_lt w)).elim
      · exact ⟨⟨i, u, z⟩, Finset.mem_univ _, by
          change (i, (Split i) (Sum.inl u), (Split i) (Sum.inr z)) = (i, a, b)
          rw [hpos, ← (Split i).symm_apply_eq.mp hf]⟩
    · have ha' : (Split i) (Sum.inr v) = a := ((Split i).symm_apply_eq.mp he).symm
      exact (not_lt_of_ge (ha' ▸ signatureSplitFinEquiv_inr_ge v) ha).elim
  · intro h
    obtain ⟨⟨j, u, v⟩, _, he⟩ := Finset.mem_map.mp h
    rw [← he]
    have ha := signatureSplitFinEquiv_inl_lt (n := n) (r := p j) u
    have hb := signatureSplitFinEquiv_inr_ge (n := n) (r := p j) v
    exact (mem_unitaryLieCrossRoots p _).mpr ⟨ha, hb⟩

theorem card_unitaryLieCrossRoots :
    (unitaryLieCrossRoots (n := n) p).card = unitaryLieBoostCrossCard n p := by
  rw [crossRoots_eq_map, Finset.card_map, Finset.card_univ, unitaryLieBoostCrossCard]

theorem unitaryLieCollisionDegree_eq_card_compactRoots_add_cross :
    unitaryLieCollisionDegree ι n =
      (unitaryLieCompactRoots (n := n) p).card + unitaryLieBoostCrossCard n p := by
  rw [← card_unitaryLieCrossRoots, unitaryLieCollisionDegree, unitaryLieCompactRoots,
    unitaryLieCrossRoots, add_comm, Finset.card_filter_add_card_filter_not]

theorem unitaryLieVandermonde_eq_rootGapProduct (θ : Angles) :
    unitaryLieVandermonde θ =
      Complex.I ^ unitaryLieCollisionDegree ι n * (↑(∏ r ∈ AllRoots, unitaryLieRootGap r θ) : ℂ) := by
  calc
    unitaryLieVandermonde θ = ∏ r ∈ AllRoots, Complex.I * (unitaryLieRootGap r θ : ℂ) := by
      simp only [unitaryLieVandermonde, collisionRoots, Pi.zero_apply, and_true,
        Finset.prod_filter, Fintype.prod_prod_type, unitaryLieRootGap_apply, mul_comm Complex.I]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, unitaryLieCollisionDegree, Complex.ofReal_prod]

theorem rootGapProduct_eq_compact_mul_cross (θ : Angles) :
    (∏ r ∈ AllRoots, unitaryLieRootGap r θ) =
      unitaryLieCompactRootProduct p θ * ∏ r ∈ unitaryLieCrossRoots p, unitaryLieRootGap r θ := by
  rw [unitaryLieCompactRootProduct, unitaryLieCompactRoots, unitaryLieCrossRoots]
  rw [mul_comm]
  exact (Finset.prod_filter_mul_prod_filter_not AllRoots (IsCrossRoot p) _).symm

/-- The total mass of the compact factors of the boost measure. -/
def unitaryLieCompactTraceMass : ℝ :=
  ∏ i, (unitaryLieCompactTraceHaar n p i).real univ

private theorem unitaryWeightedLieOrbital_smul_measure
    (a : ℝ≥0) (μ : Measure G) (F : A → ℂ) (θ : Angles) :
    unitaryWeightedLieOrbital (a • μ) F θ =
      (a : ℂ) * unitaryWeightedLieOrbital μ F θ := by
  rw [unitaryWeightedLieOrbital, unitaryLieTorusOrbitGroupIntegral, integral_smul_nnreal_measure]
  simp only [unitaryWeightedLieOrbital, unitaryLieTorusOrbitGroupIntegral, NNReal.smul_def,
    Complex.real_smul]
  ring

/-- At sign-aligned angles the trace-normalized weighted integral is the
compact-root product times the scalar orthant profile and the trace mass. -/
theorem unitaryWeightedLieOrbital_eq_compactRootProduct_profile
    (μ : Measure G) [μ.IsHaarMeasure] {c : ℝ} (hc : 0 < c)
    (hμ : HasTraceDensity ι n μ (unitaryMatrices ι n p) (unitaryLie ι n p) c)
    {θ : Angles} (hθ : θ ∈ unitaryLiePositiveAngles p) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {F : A → ℂ} (hF : EqOn F (fun X => φ (unitaryLieConeTrace p X)) (unitaryLiePositiveCone p)) :
    unitaryWeightedLieOrbital μ F θ =
      ((c * Real.pi ^ unitaryLieBoostCrossCard n p * unitaryLieCompactTraceMass (n := n) p : ℝ) : ℂ) *
        Complex.I ^ unitaryLieCollisionDegree ι n *
        ((unitaryLieCompactRootProduct p θ : ℂ) *
          unitaryOrthantProfile (Σ i, Pairs i) φ (unitaryLieConeTrace p (torusAngleMap ι n θ))) := by
  let gap (j : Σ i, Pairs i) := unitaryLieRootGap (crossRootEmbedding p j) θ
  let w (j : Σ i, Pairs i) := unitaryLieBoostWeights p θ j.1 j.2
  have hw (j : Σ i, Pairs i) : 0 < w j := unitaryLieBoostWeights_pos p hθ j.1 j.2
  have hw_eq (j : Σ i, Pairs i) : w j = 2 * gap j := rfl
  have hcancel (j : Σ i, Pairs i) : gap j * (Real.pi / w j) = Real.pi / 2 := by
    have hg : gap j ≠ 0 := by
      intro hz
      have h := hw j
      rw [hw_eq, hz, mul_zero] at h
      exact (lt_irrefl _ h)
    rw [hw_eq]
    field_simp
  have hproduct : (∏ j, gap j) * (∏ j, Real.pi / w j) =
      (Real.pi / 2) ^ unitaryLieBoostCrossCard n p := by
    rw [← Finset.prod_mul_distrib]
    simp only [hcancel, Finset.prod_const, Finset.card_univ, unitaryLieBoostCrossCard]
  have hradial :
      ((↑(∏ i, ((unitaryLieCompactTraceHaar n p i) univ).toNNReal *
        ∏ j : Pairs i, (Real.pi / unitaryLieBoostWeights p θ i j).toNNReal) : ℝ≥0) : ℝ) =
        unitaryLieCompactTraceMass (n := n) p * ∏ j, Real.pi / w j := by
    push_cast
    simp only [Real.coe_toNNReal _ (div_nonneg Real.pi_pos.le
      (unitaryLieBoostWeights_pos p hθ _ _).le)]
    rw [Finset.prod_mul_distrib, Fintype.prod_sigma]
    rfl
  rw [eq_smul_unitaryLieBoostTraceHaar n p μ hc hμ, unitaryLieBoostTraceHaar,
    unitaryWeightedLieOrbital_smul_measure, unitaryWeightedLieOrbital_smul_measure,
    unitaryWeightedLieOrbital, unitaryLieTorusOrbitGroupIntegral_eq_unitaryOrthantProfile
      p (unitaryLieCompactTraceHaar n p) hθ hφ hF,
    unitaryLieVandermonde_eq_rootGapProduct, rootGapProduct_eq_compact_mul_cross p θ,
    crossRoots_eq_map, Finset.prod_map]
  simp only [NNReal.smul_def, Complex.real_smul]
  push_cast
  rw [Real.coe_toNNReal _ hc.le]
  have hK := congrArg Complex.ofReal hradial
  have hP := congrArg Complex.ofReal hproduct
  push_cast at hK hP
  rw [hK]
  have hpow : (2 : ℂ) ^ unitaryLieBoostCrossCard n p * ((Real.pi : ℂ) / 2) ^
      unitaryLieBoostCrossCard n p = (Real.pi : ℂ) ^ unitaryLieBoostCrossCard n p := by
    rw [← mul_pow, show (2 : ℂ) * ((Real.pi : ℂ) / 2) = Real.pi by ring]
  calc
    _ = (c : ℂ) * unitaryLieCompactTraceMass (n := n) p *
        ((2 : ℂ) ^ unitaryLieBoostCrossCard n p *
          ((∏ j, (gap j : ℂ)) * ∏ j, ((Real.pi / w j : ℝ) : ℂ))) *
        Complex.I ^ unitaryLieCollisionDegree ι n *
        ((unitaryLieCompactRootProduct p θ : ℂ) *
          unitaryOrthantProfile (Σ i, Pairs i) φ (unitaryLieConeTrace p (torusAngleMap ι n θ))) := by
      push_cast
      ring
    _ = _ := by
      push_cast
      rw [hP, hpow]
      ring

end

end Langlands.RealReductive
