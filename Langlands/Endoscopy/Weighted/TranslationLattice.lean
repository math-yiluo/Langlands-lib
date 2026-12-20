import Langlands.Endoscopy.Weighted.WeightedCount

/-! # Replacing stabilizer indices by points modulo translations -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open ActionOrbital QuotientIntegration MulAction
open scoped ENNReal

variable {G : Type*} [Group G] {H : Subgroup G} {T : Subgroup H}
  {Λ : Type*} [Group Λ]

/-- A subgroup of `H` complementary to `T`, parametrized by `Λ`. -/
structure TranslationLattice (T : Subgroup H) (Λ : Type*) [Group Λ] where
  ι : Λ →* H
  disjoint : ∀ l, ι l ∈ T → l = 1
  cover : ∀ h : H, ∃ (l : Λ) (t : T), h = ι l * t.val

namespace TranslationLattice
variable (L : TranslationLattice T Λ) (K : Subgroup G)

def trans : Λ →* G := H.subtype.comp L.ι

abbrev Points := DoubleCoset.Quotient (L.trans.range : Set G) (K : Set G)

def project (x : G ⧸ K) : L.Points K :=
  DoubleCoset.mk L.trans.range K x.out

theorem project_mk (g : G) : L.project K (g : G ⧸ K) = DoubleCoset.mk L.trans.range K g := by
  have ht : g⁻¹ * (g : G ⧸ K).out ∈ K := QuotientGroup.eq.mp (Quotient.out_eq _).symm
  exact (DoubleCoset.eq.mpr ⟨1, L.trans.range.one_mem, _, ht, by simp⟩).symm

theorem project_surjective : Function.Surjective (L.project K) := by
  intro y
  exact ⟨y.out, (L.project_mk K y.out).trans (DoubleCoset.out_eq' y)⟩

theorem project_eq_iff (x y : G ⧸ K) :
    L.project K x = L.project K y ↔ ∃ l, y = L.trans l • x := by
  induction x using QuotientGroup.induction_on with | _ g =>
  induction y using QuotientGroup.induction_on with | _ h =>
  rw [L.project_mk, L.project_mk, DoubleCoset.eq]
  constructor
  · rintro ⟨_, ⟨l, rfl⟩, k, hk, rfl⟩
    exact ⟨l, QuotientGroup.mk_mul_of_mem _ hk⟩
  · rintro ⟨l, hl⟩
    have hm : (L.trans l * g)⁻¹ * h ∈ K := QuotientGroup.eq.mp hl.symm
    exact ⟨_, ⟨l, rfl⟩, _, hm, by group⟩

theorem free (hs : ∀ g, cosetStabilizer G H K g ≤ T) (l : Λ) (x : G ⧸ K)
    (hx : L.trans l • x = x) : l = 1 := by
  induction x using QuotientGroup.induction_on with | _ g =>
  have he : g⁻¹ * (L.trans l * g) ∈ K := QuotientGroup.eq.mp hx.symm
  apply L.disjoint l
  apply hs g
  change g⁻¹ * L.trans l * (g⁻¹)⁻¹ ∈ K
  rwa [inv_inv, mul_assoc]

def toOrbit (x : L.Points K) := DoubleCoset.mk H K x.out

theorem toOrbit_mk (g : G) :
    L.toOrbit K (DoubleCoset.mk L.trans.range K g) = DoubleCoset.mk H K g := by
  obtain ⟨_, ⟨l, rfl⟩, k, hk, he⟩ := DoubleCoset.mk_out_eq_mul L.trans.range K g
  exact (DoubleCoset.eq.mpr ⟨_, (L.ι l).property, k, hk, he⟩).symm

private theorem translate_eq_iff (g : G) (hs : cosetStabilizer G H K g ≤ T) (s t : T) :
    DoubleCoset.mk L.trans.range K (s.val.val * g) =
      DoubleCoset.mk L.trans.range K (t.val.val * g) ↔
    s⁻¹ * t ∈ (cosetStabilizer G H K g).subgroupOf T := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨_, ⟨l, rfl⟩, k, hk, he⟩
    have hmem : (L.ι l * s.val)⁻¹ * t.val ∈ cosetStabilizer G H K g := by
      change g⁻¹ * ((L.trans l * s.val.val)⁻¹ * t.val.val) * (g⁻¹)⁻¹ ∈ K
      rw [inv_inv, mul_assoc, mul_assoc, he, ← mul_assoc (L.trans l),
        mul_assoc (L.trans l * s.val.val), inv_mul_cancel_left, inv_mul_cancel_left]
      exact hk
    have hl : L.ι l ∈ T := by
      have h := T.mul_mem (T.inv_mem (T.mul_mem (hs hmem) (T.inv_mem t.property)))
        (T.inv_mem s.property)
      simpa [mul_assoc] using h
    rw [L.disjoint l hl, map_one, one_mul] at hmem
    exact hmem
  · intro hm
    change g⁻¹ * (s.val.val⁻¹ * t.val.val) * (g⁻¹)⁻¹ ∈ K at hm
    rw [inv_inv] at hm
    exact ⟨1, L.trans.range.one_mem, _, hm, by group⟩

/-- The remaining multiplicity in an orbit comes from the compact factor. -/
def fiberEquiv (d : DoubleCoset.Quotient (H : Set G) (K : Set G))
    (hs : cosetStabilizer G H K d.out ≤ T) :
    (T ⧸ (cosetStabilizer G H K d.out).subgroupOf T) ≃ (L.toOrbit K ⁻¹' {d}) := by
  let f : T → (L.toOrbit K ⁻¹' {d}) := fun t =>
    ⟨DoubleCoset.mk L.trans.range K (t.val.val * d.out), by
      change L.toOrbit K _ = d
      rw [L.toOrbit_mk, DoubleCoset.mk_mem_mul t.val, DoubleCoset.out_eq']⟩
  have he (s t : T) : f s = f t ↔ s⁻¹ * t ∈ (cosetStabilizer G H K d.out).subgroupOf T :=
    Subtype.ext_iff.trans (L.translate_eq_iff K d.out hs s t)
  let F : (T ⧸ (cosetStabilizer G H K d.out).subgroupOf T) → (L.toOrbit K ⁻¹' {d}) :=
    Quotient.lift f (fun s t h => (he s t).mpr (QuotientGroup.leftRel_apply.mp h))
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro x y
    induction x using QuotientGroup.induction_on with | _ s =>
    induction y using QuotientGroup.induction_on with | _ t =>
    exact fun h => QuotientGroup.eq.mpr ((he s t).mp h)
  · rintro ⟨x, hx⟩
    have hx' : DoubleCoset.mk H K d.out = DoubleCoset.mk H K x.out :=
      (DoubleCoset.out_eq' d).trans (show L.toOrbit K x = d from hx).symm
    obtain ⟨h, hh, k, hk, hk'⟩ := DoubleCoset.eq.mp hx'
    obtain ⟨l, t, ht⟩ := L.cover ⟨h, hh⟩
    have hh' : h = L.trans l * t.val.val := congrArg Subtype.val ht
    refine ⟨t, Subtype.ext ?_⟩
    change DoubleCoset.mk L.trans.range K (t.val.val * d.out) = x
    apply Eq.trans _ (DoubleCoset.out_eq' x)
    exact DoubleCoset.eq.mpr ⟨_, ⟨l, rfl⟩, k, hk, by rw [hk', hh', mul_assoc (L.trans l)]⟩

/-- Pull the weight of the orbit back to the translation quotient. -/
def weight (w : LeftQuotient H → ℝ) (x : L.Points K) : ℝ :=
  w (leftQuotientMap H (L.toOrbit K x).out)

theorem weight_mk (w : LeftQuotient H → ℝ)
    (hk : ∀ g k : G, k ∈ K → w (leftQuotientMap H (g * k)) = w (leftQuotientMap H g))
    (g : G) : L.weight K w (L.project K g) = w (leftQuotientMap H g) := by
  rw [weight, L.project_mk, L.toOrbit_mk]
  obtain ⟨h, hh, k, ha, he⟩ := DoubleCoset.mk_out_eq_mul H K g
  have eq : leftQuotientMap H (h * g) = leftQuotientMap H g := by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simpa [mul_inv_rev] using H.inv_mem hh
  rw [he, hk _ k ha, eq]

section Compact
variable [TopologicalSpace G] [IsTopologicalGroup G] (U : OpenSubgroup G)

omit [IsTopologicalGroup G] in
private theorem stabilizer_set (g : G) :
    (cosetStabilizer G H U.toSubgroup g : Set H) = {h : H | g⁻¹ * (h : G) * g ∈ U} := by
  ext a
  change g⁻¹ * a.val * (g⁻¹)⁻¹ ∈ U ↔ _
  rw [inv_inv]
  rfl

theorem stabilizer_le (hc : IsClosed (H : Set G)) (hU : IsCompact (U : Set G))
    (hmax : ∀ J : Subgroup H, IsCompact (J : Set H) → J ≤ T) (g : G) :
    cosetStabilizer G H U.toSubgroup g ≤ T := by
  apply hmax
  rw [stabilizer_set]
  exact hc.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((Homeomorph.mulLeft g⁻¹).isCompact_preimage.mpr
      ((Homeomorph.mulRight g).isCompact_preimage.mpr hU))

private theorem finite_quotient (ht : IsCompact (T : Set H))
    (d : DoubleCoset.Quotient (H : Set G) (U : Set G)) :
    Finite (T ⧸ (cosetStabilizer G H U.toSubgroup d.out).subgroupOf T) := by
  let J := cosetStabilizer G H U.toSubgroup d.out
  have ho : IsOpen (J : Set H) := by
    rw [show J = cosetStabilizer G H U.toSubgroup d.out from rfl, stabilizer_set]
    exact U.isOpen.preimage (show Continuous (fun a : H => d.out⁻¹ * a.val * d.out) by fun_prop)
  have := Langlands.Haar.finiteIndex_subgroupOf_compact_open T J ht ho
  exact inferInstanceAs (Finite (T ⧸ J.subgroupOf T))

theorem finite_support (hc : IsClosed (H : Set G)) (hU : IsCompact (U : Set G))
    (ht : IsCompact (T : Set H))
    (hmax : ∀ J : Subgroup H, IsCompact (J : Set H) → J ≤ T) (w : LeftQuotient H → ℝ)
    {S : Set (LeftQuotient H)} (hs : IsCompact S) (hw : Function.support w ⊆ S) :
    (Function.support (L.weight U.toSubgroup w)).Finite := by
  refine Set.Finite.of_finite_fibers (L.toOrbit U.toSubgroup) ?_ ?_
  · have cover : S ⊆ ⋃ d, compactOpenDoubleCoset H U d := by
      intro q _
      induction q using Quotient.inductionOn with
      | h g =>
        exact Set.mem_iUnion.mpr ⟨_, (leftQuotientMap_mem_compactOpenDoubleCoset H U g _).mpr rfl⟩
    obtain ⟨s, h⟩ := hs.elim_finite_subcover _ (isOpen_compactOpenDoubleCoset H U) cover
    refine s.finite_toSet.subset ?_
    rintro _ ⟨y, hy, rfl⟩
    let d := L.toOrbit U.toSubgroup y
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h (show leftQuotientMap H d.out ∈ S from hw hy))
    obtain ⟨hi, he⟩ := Set.mem_iUnion.mp hi
    have hd := (leftQuotientMap_mem_compactOpenDoubleCoset H U d.out i).mp he
    rw [DoubleCoset.out_eq'] at hd
    change d ∈ s
    rwa [hd]
  · intro d _
    have := finite_quotient U ht d
    have he := L.fiberEquiv U.toSubgroup d (stabilizer_le U hc hU hmax d.out)
    exact (Set.finite_coe_iff.mp (Finite.of_equiv _ he)).subset Set.inter_subset_right

theorem tsum_weight (hc : IsClosed (H : Set G)) (hU : IsCompact (U : Set G))
    (ht : IsCompact (T : Set H))
    (hmax : ∀ J : Subgroup H, IsCompact (J : Set H) → J ≤ T) (w : LeftQuotient H → ℝ) :
    (∑' y, ENNReal.ofReal (L.weight U.toSubgroup w y)) =
      ∑' d : DoubleCoset.Quotient (H : Set G) (U : Set G),
        ENNReal.ofReal (w (leftQuotientMap H d.out)) *
          ((cosetStabilizer G H U.toSubgroup d.out).relIndex T : ℝ≥0∞) := by
  rw [← ENNReal.tsum_fiberwise _ (L.toOrbit U.toSubgroup)]
  refine tsum_congr fun d => ?_
  let J := cosetStabilizer G H U.toSubgroup d.out
  have := finite_quotient U ht d
  let e := L.fiberEquiv U.toSubgroup d (stabilizer_le U hc hU hmax d.out)
  let := Fintype.ofFinite (T ⧸ J.subgroupOf T)
  rw [← e.tsum_eq, tsum_fintype]
  have he (s : T ⧸ J.subgroupOf T) :
      L.weight U.toSubgroup w (e s).val = w (leftQuotientMap H d.out) := by
    rw [weight, show L.toOrbit U.toSubgroup (e s).val = d from (e s).property]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, ← Nat.card_eq_fintype_card]
  rfl

end Compact
end TranslationLattice

namespace LieSumData

variable {F : Type*} [Field F] (D : LieSumData F) (c : D.C)
  (K : OpenSubgroup D.G) {T : Subgroup (stabilizer D.G (D.point c))}
  (L : TranslationLattice T Λ)

/-- When only finitely many translation classes have nonzero weight, the
geometric count is their ordinary sum. -/
theorem weightedCount_eq_sum (hK : IsCompact (K : Set D.G))
    (ht : IsCompact (T : Set (stabilizer D.G (D.point c))))
    (hmax : ∀ J : Subgroup (stabilizer D.G (D.point c)),
      IsCompact (J : Set (stabilizer D.G (D.point c))) → J ≤ T)
    [Fintype (Function.support (L.weight K.toSubgroup (D.weightedUnit c)))] :
    ((D.weightedCount c K T).toReal : ℂ) =
      ∑ x : Function.support (L.weight K.toSubgroup (D.weightedUnit c)),
        (L.weight K.toSubgroup (D.weightedUnit c) x.val : ℂ) := by
  let w := L.weight K.toSubgroup (D.weightedUnit c)
  have hs : Function.support (fun y => ENNReal.ofReal (w y)) ⊆ Function.support w := by
    intro y hy he
    exact hy (by simp [show w y = 0 from he])
  have he (y) : 0 ≤ w y := D.weightedUnit_nonneg c _
  rw [weightedCount, ← L.tsum_weight K (D.closed c) hK ht hmax,
    ← tsum_subtype_eq_of_support_subset hs, tsum_fintype, ENNReal.toReal_sum
      (fun _ _ => ENNReal.ofReal_ne_top), Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun x _ => congrArg Complex.ofReal (ENNReal.toReal_ofReal (he x.val))

end LieSumData
end Langlands.Endoscopy.Weighted
