import Langlands.Representation.Exponents.TemperedLatticeRay
import Langlands.Representation.Jacquet.ProductFactorCompression

/-! # Weighted coefficient decay for a finite family of standard rays -/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal BigOperators

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme BruhatTits.SpecialCompact RepresentedParabolic
open Langlands.AlgebraicGeometry.PointTopology

private theorem strict_rate_of_normalized_bound {q b : ℂ} {t : ℝ} (ht : 1 < t)
    (hq : 1 < ‖q‖) (hb : ‖q * b‖ ≤ 1) : ‖b‖ < (‖q‖ ^ t⁻¹)⁻¹ := by
  have hp : 0 < ‖q‖ := zero_lt_one.trans hq
  rw [← one_div, lt_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  by_cases hz : b = 0
  · simp [hz]
  rw [norm_mul, mul_comm] at hb
  have hlt : ‖q‖ ^ t⁻¹ < ‖q‖ := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hq (inv_lt_one_of_one_lt₀ ht)
  exact (mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr hz)).trans_le hb

private theorem weighted_rate_of_strict_rate {q a t : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hb : a < (q ^ t⁻¹)⁻¹) : a ^ 2 * (q ^ 2) ^ t⁻¹ < 1 := by
  have hp := Real.rpow_pos_of_pos hq t⁻¹
  rw [← one_div, lt_div_iff₀ hp] at hb
  rw [← Real.rpow_pow_comm hq.le, ← mul_pow]
  exact pow_lt_one₀ (mul_pos ha hp).le hb (by decide)

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance analyticDecayPointTopology : TopologicalSpace (rationalPoints G) := pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

set_option maxHeartbeats 1400000 in
/-- The lattice bound for the power `2*t` with `t > 1`. The weight is the
inverse Haar modulus raised to `1/t`. -/
theorem temperedLatticeCoefficientDecay
    (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν)
    (hU : ∀ J, IsClosed (unipotent i ν J : Set (rationalPoints G)))
    (A : SmoothRep.{0,u,v} ℂ (rationalPoints G)) (hcone : IsNormalizedExponentTempered hG A)
    (K0 : Subgroup (rationalPoints G)) (hBasis : SimultaneousStandardBasisAt i ν K0)
    (I : Type w) [Fintype I] [DecidableEq I]
    (J : I → Finset (SimpleRoot i ν)) (x : I → cocharacterLattice T)
    (hzero : ∀ a β, β ∈ J a → simpleRootPairing i ν β (x a) = 0)
    (hpos : ∀ a β, β ∉ J a → 0 < simpleRootPairing i ν β (x a))
    (hout : ∀ a, ∃ β, β ∉ J a)
    (z : ∀ a, Subgroup.center (levi i ν (J a)))
    (hz : ∀ a, ((z a : levi i ν (J a)) : rationalPoints G) = uniformizerPowers i (.ofAdd (x a)))
    (t : ℝ) (ht : 1 < t) (φ : SmoothDual A.representation) (v : A) :
    ∃ r : I → ℝ, (∀ a, 0 < r a ∧ r a ^ 2 *
      ((((HaarModulus.closedRestrictCharacter (unipotent i ν (J a)) (hU (J a))
        (levi i ν (J a)) (levi_le_normalizer i ν (J a))
        (z a : levi i ν (J a)) : ℝ≥0) : ℝ))⁻¹) ^ t⁻¹ < 1) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : I → ℕ,
        ‖(φ : Module.Dual ℂ A) (A.representation
          (uniformizerPowers i (.ofAdd (∑ a, n a • x a))) v)‖ ≤ C * ∏ a, r a ^ n a := by
  classical
  have hA : A.IsAdmissible := hcone.1
  have := hG.smooth
  have hfinite := hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν
  have hexists : ∀ J : Finset (SimpleRoot i ν),
      ∃ ζ, IsStandardCocharacter i ν (rootSet i ν J) ζ := fun J =>
    (standardCocharacter k G hG T i hi ν hν (rootSet i ν J) (rootSet_subset i ν J)).1
  obtain ⟨B, hB, hBJ⟩ := hBasis
  have hnonneg : ∀ a β, 0 ≤ simpleRootPairing i ν β (x a) := by
    intro a β
    by_cases hβ : β ∈ J a
    · exact (hzero a β hβ).ge
    · exact (hpos a β hβ).le
  have hstandard : ∀ a, IsStandardCocharacter i ν (rootSet i ν (J a)) (x a) := by
    intro a
    refine ⟨rootSet_subset i ν (J a), ?_, ?_⟩
    · rintro β ⟨b, hb, rfl⟩
      exact hzero a b hb
    · intro β hβ hβJ
      exact hpos a ⟨β, hβ⟩
        (fun h => hβJ ((val_mem_rootSet i ν (J a) ⟨β, hβ⟩).mpr h))
  obtain ⟨Kv, hv⟩ := A.isSmooth v
  obtain ⟨Kφ, hφ⟩ := φ.property
  obtain ⟨H, hKB, hKle⟩ := hB.2.mem_iff.mp (Kv ⊓ Kφ).mem_nhds_one
  let K : OpenSubgroup (RationalPoint k G.X) := ⟨H, (hB.1 H hKB).2.2.1⟩
  have hle : H ≤ Kv.toSubgroup ⊓ Kφ.toSubgroup := hKle
  have hvK : v ∈ fixedVectors A.representation H :=
    fixedVectors_antitone A.representation (le_trans hle inf_le_left) hv
  have hφK : (φ : Module.Dual ℂ A) ∈ fixedVectors A.representation.dual H :=
    fixedVectors_antitone A.representation.dual (le_trans hle inf_le_right) hφ

  let e : (I → ℕ) →+ cocharacterLattice T :=
    { toFun := fun n => ∑ a, n a • x a
      map_zero' := by simp
      map_add' := by
        intro m n
        simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib] }
  let τ : Multiplicative (I → ℕ) →* RationalPoint k G.X :=
    (uniformizerPowers i).comp e.toMultiplicative
  have hgen : ∀ a, τ (.ofAdd (Pi.single a 1)) =
      ((z a : levi i ν (J a)) : RationalPoint k G.X) := by
    intro a
    rw [hz a]
    simp [τ, e, Pi.single_apply]
  have hbasis : ∀ a, Jacquet.HasIwahoriContractionBasis
      (unipotent i ν (J a)) (levi i ν (J a))
      (standardOppositeUnipotentPoints i ν (rootSet i ν (J a))) := by
    intro a
    exact SimultaneousStandardBasisAt.hasIwahoriContractionBasis i ν hi
      (show SimultaneousStandardBasisAt i ν K0 from ⟨B, hB, hBJ⟩)
      (rootSet_subset i ν (J a)) (hstandard a)
  have hcon : ∀ a, Jacquet.IsIwahoriContraction K
      (unipotent i ν (J a)) (levi i ν (J a))
      (standardOppositeUnipotentPoints i ν (rootSet i ν (J a)))
      ((z a : levi i ν (J a)) : RationalPoint k G.X) := by
    intro a
    obtain ⟨-, A₁, q₁, hA₁, hmem₁⟩ :=
      hBJ (rootSet i ν (J a)) (rootSet_subset i ν (J a))
    have hch := RationalCoefficientDecay.uniformizer_mem_chambers i ν hi hfinite
      (J a) (hexists (J a)) hA₁ (x a) (hzero a) (hnonneg a)
    rw [hz a]
    exact isIwahoriContraction_of_contractionAndCofinality K.isOpen
      (hmem₁ K.toSubgroup hKB).1 (hmem₁ K.toSubgroup hKB).2
      (uniformizerPowers_mem_levi i ν (J a) (x a))
      hch.1 hch.2.1 (hch.2.2 (hpos a))
  obtain ⟨-, A₀, q₀, hA₀, hmem₀⟩ :=
    hBJ (rootSet i ν ∅) (rootSet_subset i ν ∅)
  have hmember := hmem₀ K.toSubgroup hKB
  have hfactor : ∀ k ∈ K,
      ∃ l ∈ K.toSubgroup ⊓ standardOppositeUnipotentPoints i ν (rootSet i ν ∅),
      ∃ m ∈ K.toSubgroup ⊓ levi i ν ∅,
      ∃ u ∈ K.toSubgroup ⊓ unipotent i ν ∅, k = l * m * u := by
    intro k hk
    obtain ⟨⟨l, m, u⟩, heq⟩ := hmember.1.2 ⟨k, hk⟩
    exact ⟨l, l.property, m, m.property, u, u.property,
      (congrArg Subtype.val heq).symm⟩
  have hch₀ : ∀ n : I → ℕ,
      τ (.ofAdd n) ∈ standardComponentCA i q₀ ∧
        τ (.ofAdd n) ∈ standardComponentCAplus i ν (rootSet i ν ∅) q₀ := by
    intro n
    have hnn : ∀ β, 0 ≤ simpleRootPairing i ν β (∑ a, n a • x a) := by
      intro β
      rw [map_sum]
      apply Finset.sum_nonneg
      intro a _
      rw [map_nsmul]
      exact nsmul_nonneg (hnonneg a β) _
    have hc := RationalCoefficientDecay.uniformizer_mem_chambers i ν hi hfinite
      ∅ (hexists ∅) hA₀ (∑ a, n a • x a) (by simp) hnn
    exact ⟨hc.1, hc.2.1⟩
  have hup : ∀ n u, u ∈ K.toSubgroup ⊓ unipotent i ν ∅ →
      τ (.ofAdd n) * u * (τ (.ofAdd n))⁻¹ ∈ K := by
    intro n u hu
    exact ((hmember.2.2.1 _ (hch₀ n).2).1 ⟨u, hu, rfl⟩).1
  have hlow : ∀ n l,
      l ∈ K.toSubgroup ⊓ standardOppositeUnipotentPoints i ν (rootSet i ν ∅) →
      (τ (.ofAdd n))⁻¹ * l * τ (.ofAdd n) ∈ K := by
    intro n l hl
    have h := (hmember.2.2.1 _ (hch₀ n).2).2 ⟨l, hl, rfl⟩
    have h' : (τ (.ofAdd n))⁻¹ * l * ((τ (.ofAdd n))⁻¹)⁻¹ ∈ K.toSubgroup := h.1
    rw [inv_inv] at h'
    exact h'
  have hmid : ∀ n m, m ∈ K.toSubgroup ⊓ levi i ν ∅ →
      (τ (.ofAdd n))⁻¹ * m * τ (.ofAdd n) ∈ K := by
    intro n m hm
    have hm' : m ∈ ambientConjugate (τ (.ofAdd n))
        ((K.toSubgroup ⊓ levi i ν ∅ : Subgroup (RationalPoint k G.X)) :
          Set (RationalPoint k G.X)) := by
      rw [hmember.2.1 _ (hch₀ n).1]
      exact hm
    obtain ⟨y, hy, heq⟩ := hm'
    have heq' : (τ (.ofAdd n))⁻¹ * m * τ (.ofAdd n) = y := by
      rw [← heq]
      group
    rw [heq']
    exact hy.1
  have hK : IsCompact (K : Set (rationalPoints G)) := (hB.1 K.toSubgroup hKB).2.2.2
  let q : I → ℂ := fun a => HaarModulus.closedInverseHalfCharacter (unipotent i ν (J a))
    (hU (J a)) (levi i ν (J a)) (levi_le_normalizer i ν (J a)) (z a).val
  have hq : ∀ a, 1 < ‖q a‖ := fun a => one_lt_norm_inverseHalf_standard hG i hi ν hν
    (J a) (x a) (hstandard a) (hU (J a)) (z a) (hz a) (hout a)
  have hev : ∀ a (ev : ℂ) (y : fixedVectors A.representation K.toSubgroup), y ≠ 0 →
      Jacquet.compressedAction A.representation hA.1 K hK
        (τ (.ofAdd (Pi.single a 1))) y = ev • y → ‖ev‖ < (‖q a‖ ^ t⁻¹)⁻¹ := by
    intro a ev y hy hev
    rw [hgen a] at hev
    apply strict_rate_of_normalized_bound ht (hq a)
    exact Jacquet.norm_normalized_compression_eigenvalue_le (unipotent i ν (J a))
      (levi i ν (J a)) _ (hU (J a)) (levi_le_normalizer i ν (J a)) (hbasis a) A hA K hK
      (z a) (hcon a) 1 zero_le_one (norm_centralExponent_le_one_standard hG i hi ν hν
        (J a) (x a) (hstandard a) (hU (J a)) (z a) (hz a) A hcone) ev y hy hev
  obtain ⟨r, hr, C, hC, hbound⟩ := compressedLatticeCoefficientBound (rationalPoints G) A I
    A.representation hA K hK (unipotent i ν ∅) (levi i ν ∅)
    (standardOppositeUnipotentPoints i ν (rootSet i ν ∅)) hfactor τ hup hlow hmid
    (fun a => (‖q a‖ ^ t⁻¹)⁻¹)
    (fun a => inv_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans (hq a)) _)) hev
    ⟨v, hvK⟩ (φ : Module.Dual ℂ A) hφK
  refine ⟨r, fun a => ⟨(hr a).1, ?_⟩, C, hC, hbound⟩
  have hw : ‖q a‖ ^ 2 =
      (((HaarModulus.closedRestrictCharacter (unipotent i ν (J a)) (hU (J a))
        (levi i ν (J a)) (levi_le_normalizer i ν (J a)) (z a).val : ℝ≥0) : ℝ))⁻¹ :=
    HaarNormalizedLatticeBound.norm_inverseHalfCharacter_sq _ _
  rw [← hw]
  exact weighted_rate_of_strict_rate (zero_lt_one.trans (hq a)) (hr a).1 (hr a).2

end Langlands.Aubert.General.RationalPointFamily
