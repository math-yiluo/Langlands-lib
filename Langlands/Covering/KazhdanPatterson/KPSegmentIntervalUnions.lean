import Langlands.Covering.KazhdanPatterson.KPSegmentIntervalSupport

/-! # Union and intersection of weakly preceding genuine segments -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

private abbrev Segment := KPCuspidalSegment.{u, u} hn hA K H c D ε
local notation "Seg" => (Segment (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε))

namespace KPCuspidalSegment

private theorem degree_lt_of_support_ssubset {A B : Seg}
    (h : A.val.support ⊂ B.val.support) : A.val.degree < B.val.degree := by
  have hlen := Set.ncard_lt_ncard h B.val.support_finite
  rw [support_ncard, support_ncard] at hlen
  change A.val.length * A.val.rank < B.val.length * B.val.rank
  rw [KPSegment.rank_eq_of_support_subset h.le]
  exact Nat.mul_lt_mul_of_pos_right hlen B.val.rank_pos

/-- Weak precedence supplies a union segment of strictly larger degree than
each original segment. Its intersection is empty or a segment, and the two
new degrees sum to the original total degree. -/
theorem WeaklyPrecedes.exists_union_intersection {A B : Seg} (h : A.WeaklyPrecedes B) :
    ∃ (E U : Seg), A.IsWeaklyEquivalent E ∧ E.Precedes B ∧
      U.val.support = E.val.support ∪ B.val.support ∧
      A.val.degree < U.val.degree ∧ B.val.degree < U.val.degree ∧
      ((E.val.support ∩ B.val.support = ∅ ∧ U.val.degree = A.val.degree + B.val.degree) ∨
        ∃ J : Seg, J.val.support = E.val.support ∩ B.val.support ∧
          J.val.degree + U.val.degree = A.val.degree + B.val.degree) := by
  obtain ⟨E, hE, hprec⟩ := h
  have hdata := hprec
  obtain ⟨hlink, δ, b, l, hl, hδ, hB, hab, hends, hmeet⟩ := hdata
  let a := δ.val.start
  let p := a + (δ.val.length : ℤ)
  let q := b + (l : ℤ)
  have hposU : 0 < (q - a).toNat := by dsimp [q, a]; omega
  let U := δ.interval a (q - a).toNat hposU
  have hfirst : (δ.interval a δ.val.length δ.val.length_pos).val.support = E.val.support := hδ
  have hUEB : U.val.support = E.val.support ∪ B.val.support := by
    rw [← hfirst, ← hB]
    exact δ.interval_support_union δ.val.length_pos hl hab.le hends.le hmeet
  have hEsub : E.val.support ⊂ U.val.support := by
    rw [hUEB]
    exact lt_of_le_not_ge Set.subset_union_left (fun h => hlink.2.1 (Set.subset_union_right.trans h))
  have hBsub : B.val.support ⊂ U.val.support := by
    rw [hUEB]
    exact lt_of_le_not_ge Set.subset_union_right (fun h => hlink.1 (Set.subset_union_left.trans h))
  refine ⟨E, U, hE, hprec, hUEB, hE.degree_eq.symm ▸ degree_lt_of_support_ssubset hEsub,
    degree_lt_of_support_ssubset hBsub, ?_⟩
  have hEB : E.val.support ∩ B.val.support = δ.lineClass '' Set.Ico b p := by
    rw [← hfirst, ← hB]
    exact δ.interval_support_inter δ.val.length_pos hl hab.le hends.le
  by_cases hp : b < p
  · have hJpos : 0 < (p - b).toNat := by omega
    let J := δ.interval b (p - b).toNat hJpos
    have hJend : b + ((p - b).toNat : ℤ) = p := by omega
    have hJ : J.val.support = E.val.support ∩ B.val.support := by
      change (δ.interval b (p - b).toNat hJpos).val.support = _
      rw [δ.interval_support_eq_image_Ico, hJend, hEB]
    exact Or.inr ⟨J, hJ, degree_inter_add_degree_union hE hUEB hJ⟩
  · have hdis : E.val.support ∩ B.val.support = ∅ := by
      rw [hEB, Set.Ico_eq_empty hp, Set.image_empty]
    exact Or.inl ⟨hdis, degree_union_of_inter_eq_empty hE hUEB hdis⟩

/-- A union segment for a weakly preceding pair, chosen by
`WeaklyPrecedes.exists_union_intersection`: its support is the union of the support
of `B` with that of a segment weakly equivalent to `A` and preceding `B`. -/
noncomputable def WeaklyPrecedes.union {A B : Seg} (h : A.WeaklyPrecedes B) : Seg :=
  h.exists_union_intersection.choose_spec.choose

/-- The chosen union segment has strictly larger degree than both segments. -/
theorem WeaklyPrecedes.degree_lt_union {A B : Seg} (h : A.WeaklyPrecedes B) :
    A.val.degree < h.union.val.degree ∧ B.val.degree < h.union.val.degree := by
  obtain ⟨_, _, _, h₁, h₂, _⟩ := h.exists_union_intersection.choose_spec.choose_spec
  exact ⟨h₁, h₂⟩

end KPCuspidalSegment

end Langlands.KazhdanPatterson
