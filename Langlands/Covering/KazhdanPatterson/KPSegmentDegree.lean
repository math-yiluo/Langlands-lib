import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact
import Langlands.JacquetLanglands.UnitarizableEssentiallySquareIntegrable
import Mathlib.Data.Set.Card

/-! # Degrees of genuine cuspidal segments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection sectionMap projection_sectionMap)
open scoped commutatorElement NNReal

attribute [local instance] trivialCoefficientAction

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- The norm of the determinant detects real twists on an irreducible cover representation. -/
private theorem realPowerExponents_eq_of_equiv {r : ℕ} (hr : 0 < r)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) :
    letI := D.topology
    ∀ (ρ : SmoothRep.{0, uF, uV} ℂ σ.Extension), ρ.IsIrreducible →
      ∀ {s t : ℝ},
        (twist (kpRealPowerCharacter (projection σ) s) ρ.representation).Equiv
          (twist (kpRealPowerCharacter (projection σ) t) ρ.representation) → s = t := by
  let := D.topology
  intro ρ hρ s t e
  let a := JacquetLanglands.uniformizerScalarCenter F r
  let x := sectionMap σ (a : GeneralLinear r F)
  have hx : x ^ n ∈ Subgroup.center σ.Extension := by
    rw [Subgroup.mem_center_iff]
    intro y
    have hk : ⁅x, y⁆ ∈ (projection σ).ker := by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      change Commute (projection σ (sectionMap σ (a : GeneralLinear r F))) (projection σ y)
      rw [projection_sectionMap]
      exact (Subgroup.mem_center_iff.mp a.property _).symm
    exact (pow_mul_eq_mul_pow_of_commutator_mem_center n (σ.ker_projection_le_center hk)
      (σ.ker_projection_pow n (fun b => Subtype.ext b.property) _ hk)).symm
  let z : Subgroup.center σ.Extension := ⟨x ^ n, hx⟩
  obtain ⟨ω, hω⟩ := exists_centralCharacter_of_irreducible_localCover σ D ρ hρ
  let := hρ
  let : Nontrivial ρ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ σ.Extension)
    ρ.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : ρ)
  have hev : e v ≠ 0 := by
    intro h
    apply hv
    exact e.injective (by simpa using h)
  have he := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap z.val v
  change e ((kpRealPowerCharacter (projection σ) s z.val : ℂ) • ρ.representation z.val v) =
    (kpRealPowerCharacter (projection σ) t z.val : ℂ) • ρ.representation z.val (e v) at he
  simp only [hω z, map_smul, smul_smul] at he
  have hχ := mul_right_cancel₀ (ω z).ne_zero (smul_left_injective ℂ hev he)
  let ν := JacquetLanglands.determinantNorm F r
  have hz : projection σ z.val = (a : GeneralLinear r F) ^ n := by
    simp only [z, x, map_pow, projection_sectionMap]
  have hb : ((ν (projection σ z.val) : ℝ≥0) : ℝ) = ((ν a : ℝ≥0) : ℝ) ^ n := by
    rw [hz, map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow]
  have ha0 : (0 : ℝ) < ((ν a : ℝ≥0) : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (ν a).ne_zero : (0 : ℝ≥0) < (ν a : ℝ≥0))
  have ha1 : ((ν a : ℝ≥0) : ℝ) ≠ 1 :=
    JacquetLanglands.determinantNorm_uniformizerScalarCenter_ne_one hr
  have hb0 : (0 : ℝ) < ((ν (projection σ z.val) : ℝ≥0) : ℝ) := by
    rw [hb]
    exact pow_pos ha0 n
  have hb1 : ((ν (projection σ z.val) : ℝ≥0) : ℝ) ≠ 1 := by
    rw [hb]
    exact ha1 ∘ (pow_eq_one_iff_of_nonneg ha0.le (NeZero.ne n)).mp
  apply (Real.rpow_right_inj hb0 hb1).mp
  dsimp only [ν]
  simp only [JacquetLanglands.determinantNorm_coe]
  exact Complex.ofReal_injective (by simpa only [coe_kpRealPowerCharacter] using hχ)

section Support

variable {A : Type*} [CommGroup A]
  {σ : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) A}
  {D : ∀ r, LocalSplitData (projection (σ r))} {ε : FaithfulCoefficientCharacter A}

namespace KPSegment

/-- Each segment has finite support, as it is indexed by finitely many positions. -/
theorem support_finite (Δ : KPSegment σ D ε) : Δ.support.Finite :=
  Set.finite_range _

/-- An inclusion of segment supports forces equality of the ranks of their members. -/
theorem rank_eq_of_support_subset {Δ Γ : KPSegment σ D ε}
    (h : Δ.support ⊆ Γ.support) : Δ.rank = Γ.rank := by
  obtain ⟨i, hi⟩ := h (Set.mem_range_self (⟨0, Δ.length_pos⟩ : Fin Δ.length))
  exact (congrArg Sigma.fst hi).symm

end KPSegment

end Support

namespace KPCuspidalSegment

variable {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {Δ₁ Δ₂ δ₁ U J : KPCuspidalSegment.{uF, uV} hn hA K H c D ε}

/-- The position-to-member map is a bijection onto the support of a cuspidal segment. -/
def supportEquiv (Δ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε) :
    Fin Δ.val.length ≃ Δ.val.support := by
  unfold KPSegment.support
  refine Equiv.ofInjective _ ?_
  let r := Δ.val.rank
  let σ := (K r).pointwiseMul (determinantTwist H c)
  let := (D r).topology
  intro i j hij
  have hclass : (Δ.val.member i).obj.isoClass = (Δ.val.member j).obj.isoClass :=
    eq_of_heq (Sigma.mk.inj_iff.mp hij).2
  obtain ⟨e⟩ := (SmoothRep.isoClass_eq_iff _ _).mp hclass
  have he := SmoothRep.equivOfIso e
  simp only [KPSegment.member, kpRealPowerTwist_obj_representation] at he
  have h := realPowerExponents_eq_of_equiv Δ.val.rank_pos σ (D r) Δ.val.base.obj Δ.property.1.1 he
  have hstep : Δ.val.exponent ≠ 0 := Δ.property.2.1.ne'
  have hind := add_left_cancel (mul_left_cancel₀ hstep h)
  apply Fin.ext
  exact_mod_cast hind

/-- The support of a cuspidal segment has cardinality equal to its number of positions. -/
theorem support_ncard (Δ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε) :
    Δ.val.support.ncard = Δ.val.length := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr Δ.supportEquiv, Nat.card_fin]

/-- Two presentations of the same cuspidal segment have the same degree. -/
theorem degree_eq_of_support_eq (h : Δ₁.val.support = Δ₂.val.support) :
    Δ₁.val.degree = Δ₂.val.degree := by
  have hr := KPSegment.rank_eq_of_support_subset h.le
  have hl := congrArg Set.ncard h
  rw [support_ncard, support_ncard] at hl
  simp only [KPSegment.degree, hr, hl]

/-- Weak equivalence preserves segment degree. -/
theorem IsWeaklyEquivalent.degree_eq (h : IsWeaklyEquivalent Δ₁ Δ₂) :
    Δ₁.val.degree = Δ₂.val.degree := by
  obtain ⟨A, B, hr, hA₁, hB₂, -, hlen, -⟩ := h
  rw [← degree_eq_of_support_eq hA₁, ← degree_eq_of_support_eq hB₂]
  simp only [KPSegment.degree, hr, hlen]

set_option maxHeartbeats 1500000 in
/-- Inclusion-exclusion for the degree of the union and the nonempty intersection. -/
theorem degree_inter_add_degree_union (hweak : IsWeaklyEquivalent Δ₁ δ₁)
    (hU : U.val.support = δ₁.val.support ∪ Δ₂.val.support)
    (hJ : J.val.support = δ₁.val.support ∩ Δ₂.val.support) :
    J.val.degree + U.val.degree = Δ₁.val.degree + Δ₂.val.degree := by
  have hδ : δ₁.val.support ⊆ U.val.support := by
    rw [hU]
    exact Set.subset_union_left
  have h₂ : Δ₂.val.support ⊆ U.val.support := by
    rw [hU]
    exact Set.subset_union_right
  have hJU : J.val.support ⊆ U.val.support := by
    rw [hJ]
    exact Set.inter_subset_left.trans hδ
  have hlen := Set.ncard_inter_add_ncard_union δ₁.val.support Δ₂.val.support
    δ₁.val.support_finite Δ₂.val.support_finite
  rw [← hJ, ← hU, support_ncard J, support_ncard U, support_ncard δ₁, support_ncard Δ₂] at hlen
  rw [hweak.degree_eq]
  simp only [KPSegment.degree, KPSegment.rank_eq_of_support_subset hδ,
    KPSegment.rank_eq_of_support_subset h₂, KPSegment.rank_eq_of_support_subset hJU,
    ← Nat.add_mul, hlen]

set_option maxHeartbeats 1500000 in
/-- For disjoint aligned supports the union has the full product degree. -/
theorem degree_union_of_inter_eq_empty (hweak : IsWeaklyEquivalent Δ₁ δ₁)
    (hU : U.val.support = δ₁.val.support ∪ Δ₂.val.support)
    (hJ : δ₁.val.support ∩ Δ₂.val.support = ∅) :
    U.val.degree = Δ₁.val.degree + Δ₂.val.degree := by
  have hδ : δ₁.val.support ⊆ U.val.support := by
    rw [hU]
    exact Set.subset_union_left
  have h₂ : Δ₂.val.support ⊆ U.val.support := by
    rw [hU]
    exact Set.subset_union_right
  have hlen := Set.ncard_inter_add_ncard_union δ₁.val.support Δ₂.val.support
    δ₁.val.support_finite Δ₂.val.support_finite
  rw [hJ, Set.ncard_empty, zero_add, ← hU, support_ncard U, support_ncard δ₁,
    support_ncard Δ₂] at hlen
  rw [hweak.degree_eq]
  simp only [KPSegment.degree, KPSegment.rank_eq_of_support_subset hδ,
    KPSegment.rank_eq_of_support_subset h₂, ← Nat.add_mul, hlen]

end KPCuspidalSegment

end Langlands.KazhdanPatterson
