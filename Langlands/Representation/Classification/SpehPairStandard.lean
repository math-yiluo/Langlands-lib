import Langlands.Representation.Classification.SpehPairEqualCenter
import Langlands.Representation.Classification.IrreducibleLanglandsHeadProductProof
import Langlands.Representation.Classification.SpehNeighborRectangleLengthBound
import Langlands.Representation.Classification.SpehSegmentParameters
import Langlands.Representation.Classification.SegmentSocleInversionReduction
import Langlands.Representation.Parabolic.ThreeBlockRegroupingAssembly
import Langlands.Representation.Parabolic.OrderedProductRegroupingProof

/-! Standard-module covers of products of two Speh heads: if `S` and `S'` are Langlands
heads of the centered multisegments of `Γ` (length `k`, center `c`) and `Γ'` (length `k'`,
center `c' ≤ c`), then `S × S'` is a quotient of a standard module of the union of the
two multisegments. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Classification.SpehPair

open _root_.CategoryTheory GeneralLinear PadicField.TopologicalData SegmentCenter

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

section Standard

/-- `X` is a quotient of a standard module of `a`: some precedence-ordered datum of segment
heads with multisegment `a` has induced representation mapping onto `X`. -/
def IsStandardQuotient (a : T.Multisegment.{max uF uV, uF}) {n : ℕ}
    (X : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)) :
    Prop :=
  letI := T.topology
  ∃ D : T.SegmentProductDatum.{max uF uV, uF} n, D.IsPrecedenceOrdered ∧ D.HasSegmentHeads ∧
    D.multisegment = a ∧ ∃ q : D.induced ⟶ X, Function.Surjective (SmoothRep.hom q)

/-- The underlying map of an isomorphism is surjective. -/
theorem surjective_hom_iso {G : Type uF} [Group G] [TopologicalSpace G]
    {X Y : SmoothRep.{0, uF, max uF uV} ℂ G} (e : X ≅ Y) :
    Function.Surjective (SmoothRep.hom e.hom) :=
  (SmoothRep.equivOfIso e).surjective

/-- Precomposing a surjection with an isomorphism keeps it surjective. -/
theorem surjective_hom_iso_comp {G : Type uF} [Group G] [TopologicalSpace G]
    {X Y Z : SmoothRep.{0, uF, max uF uV} ℂ G} (e : X ≅ Y) (f : Y ⟶ Z)
    (hf : Function.Surjective (SmoothRep.hom f)) :
    Function.Surjective (SmoothRep.hom (e.hom ≫ f)) := by
  rw [SmoothRep.hom_comp]
  exact hf.comp (SmoothRep.equivOfIso e).surjective

theorem IsStandardQuotient.of_surjective {a : T.Multisegment.{max uF uV, uF}} {n : ℕ}
    {X Y : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (h : IsStandardQuotient a X) (f : X ⟶ Y)
    (hf : letI := T.topology; Function.Surjective (SmoothRep.hom f)) :
    IsStandardQuotient a Y := by
  let := T.topology
  obtain ⟨D, ho, hh, hm, q, hq⟩ := h
  refine ⟨D, ho, hh, hm, q ≫ f, ?_⟩
  rw [SmoothRep.hom_comp]
  exact hf.comp hq

theorem IsStandardQuotient.of_iso {a : T.Multisegment.{max uF uV, uF}} {n : ℕ}
    {X Y : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (h : IsStandardQuotient a X) (e : X ≅ Y) : IsStandardQuotient a Y := by
  let := T.topology
  exact h.of_surjective e.hom (surjective_hom_iso e)

/-- A Langlands head is a standard quotient. -/
theorem isStandardQuotient_of_isLanglandsHead {a : T.Multisegment.{max uF uV, uF}} {n : ℕ}
    {X : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (h : a.IsLanglandsHead X) : IsStandardQuotient a X := by
  let := T.topology
  obtain ⟨D, hm, ho, hh, hhead⟩ := h
  obtain ⟨q, hq, -⟩ := hhead.2
  exact ⟨D, ho, hh, hm, SmoothRep.ofHom q, hq⟩

/-- A segment head is a standard quotient of its segment. -/
theorem isStandardQuotient_single {Γ : T.Segment.{max uF uV, uF}}
    {γ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier)}
    (hγ : T.IsSegmentHead Γ γ) : IsStandardQuotient {Γ} γ := by
  let := T.topology
  exact ⟨singleDatum Γ γ, singleDatum_isPrecedenceOrdered Γ γ, fun _ => hγ,
    singleDatum_multisegment Γ γ, (singleDatumInducedIso Γ γ).hom,
    surjective_hom_iso _⟩

/-- The product of standard quotients of `a` and `b` is a standard quotient of `a + b`
when no segment of `a` precedes a segment of `b`. -/
theorem IsStandardQuotient.prod {a b : T.Multisegment.{max uF uV, uF}} {n₁ n₂ : ℕ}
    (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    {X : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₁ F.Carrier)}
    {Y : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₂ F.Carrier)}
    (hX : IsStandardQuotient a X) (hY : IsStandardQuotient b Y)
    (hab : ∀ Γ₁ ∈ a, ∀ Γ₂ ∈ b, ¬ Γ₁.Precedes Γ₂) :
    IsStandardQuotient (a + b) (prod T h₁ h₂ X Y) := by
  let := T.topology
  obtain ⟨D, hDo, hDh, hDm, q, hq⟩ := hX
  obtain ⟨E, hEo, hEh, hEm, r, hr⟩ := hY
  refine ⟨pairDatum h₁ h₂ D E, ?_, pairDatum_hasSegmentHeads h₁ h₂ hDh hEh, ?_,
    (pairDatumInducedIso h₁ h₂ D E).hom ≫ prodMap h₁ h₂ q r, ?_⟩
  · apply pairDatum_isPrecedenceOrdered h₁ h₂ hDo hEo
    intro i j
    have hi : D.segments i ∈ a := by
      rw [← hDm]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hj : E.segments j ∈ b := by
      rw [← hEm]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    exact hab _ hi _ hj
  · rw [pairDatum_multisegment, hDm, hEm]
  · exact surjective_hom_iso_comp _ _ (prodMap_surjective h₁ h₂ q r hq hr)

/-- The rank of a Langlands head is the degree of its multisegment. -/
theorem degree_eq_of_isLanglandsHead {a : T.Multisegment.{max uF uV, uF}} {n : ℕ}
    {X : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (h : a.IsLanglandsHead X) : a.degree = n := by
  obtain ⟨D, hDm, -⟩ := h
  rw [← hDm]
  exact D.multisegment_degree

/-- An irreducible product of two Langlands heads is a Langlands head of the union of the
multisegments (Tadić's Corollary A.6(ii)). -/
theorem isLanglandsHead_prod_of_isIrreducible {a b : T.Multisegment.{max uF uV, uF}}
    {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    {X : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₁ F.Carrier)}
    {Y : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₂ F.Carrier)}
    (hX : a.IsLanglandsHead X) (hY : b.IsLanglandsHead Y)
    (hirr : letI := T.topology; (prod T h₁ h₂ X Y).IsIrreducible) :
    (a + b).IsLanglandsHead (prod T h₁ h₂ X Y) := by
  let := T.topology
  have h := irreducibleLanglandsHeadProduct.{uF, uV} F T (n₁ + n₂)
    (Shahidi.twoBlocks n₁ n₂ h₁ h₂) ![a, b] (Parabolic.pairSmoothFamily T X Y)
    (fun i => match i with
      | 0 => hX
      | 1 => hY) hirr
  have hsum : (∑ i : Fin (Shahidi.twoBlocks n₁ n₂ h₁ h₂).length, (![a, b] : Fin 2 → _) i) =
      a + b := Fin.sum_univ_two _
  rw [hsum] at h
  exact h

end Standard

section Associativity

/-- The two-block product as the normalized induction of the literal pair family. -/
def prodPairEquiv {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (A : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier))
    (B : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier)) :
    letI := T.topology
    (prod T ha hb A B).representation.Equiv
      (T.normalizedProductInduced (Shahidi.twoBlocks a b ha hb)
        (Shahidi.pairFamily A.representation B.representation)) :=
  letI := T.topology
  Parabolic.equivTrans
    (T.normalizedProductInductionObjEquiv (Shahidi.twoBlocks a b ha hb)
      (Parabolic.pairSmoothFamily T A B))
    (Parabolic.pairSmoothFamilyProductEquiv T ha hb A B)

set_option maxHeartbeats 1000000 in
/-- Associativity of the two-block product, after the rank cast along `Nat.add_assoc`. -/
def prodAssocEquiv {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (A : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier))
    (B : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier))
    (C : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear c F.Carrier)) :
    letI := T.topology
    (prod T (Nat.add_pos_left ha b) hc (prod T ha hb A B) C).representation.Equiv
      ((prod T ha (Nat.add_pos_left hb c) A (prod T hb hc B C)).representation.comp
        (reindex (R := F.Carrier) (finCongr (Nat.add_assoc a b c))).toMonoidHom) :=
  letI := T.topology
  let eL : (prod T (Nat.add_pos_left ha b) hc (prod T ha hb A B) C).representation.Equiv
      (T.normalizedProductInduced (Shahidi.twoBlocks (a + b) c (Nat.add_pos_left ha b) hc)
        (Shahidi.pairFamily
          (T.normalizedProductInduced (Shahidi.twoBlocks a b ha hb)
            (Shahidi.pairFamily A.representation B.representation))
          C.representation)) :=
    Parabolic.equivTrans (prodPairEquiv.{uF, uV} (Nat.add_pos_left ha b) hc (prod T ha hb A B) C)
      (T.normalizedProductInducedEquiv (Shahidi.twoBlocks (a + b) c (Nat.add_pos_left ha b) hc)
        fun i => match i with
          | 0 => prodPairEquiv.{uF, uV} ha hb A B
          | 1 => Representation.Equiv.refl _)
  let eR : (prod T ha (Nat.add_pos_left hb c) A (prod T hb hc B C)).representation.Equiv
      (T.normalizedProductInduced (Shahidi.twoBlocks a (b + c) ha (Nat.add_pos_left hb c))
        (Shahidi.pairFamily A.representation
          (T.normalizedProductInduced (Shahidi.twoBlocks b c hb hc)
            (Shahidi.pairFamily B.representation C.representation)))) :=
    Parabolic.equivTrans (prodPairEquiv.{uF, uV} ha (Nat.add_pos_left hb c) A (prod T hb hc B C))
      (T.normalizedProductInducedEquiv (Shahidi.twoBlocks a (b + c) ha (Nat.add_pos_left hb c))
        fun i => match i with
          | 0 => Representation.Equiv.refl _
          | 1 => prodPairEquiv.{uF, uV} hb hc B C)
  Parabolic.equivTrans eL
    (Parabolic.equivTrans
      (Parabolic.equivSymm (Parabolic.threeBlockAssociativityEquiv.{uF, uV} T
        (Parabolic.orderedProductRegrouping.{uF, max uF uV} F T) a b c ha hb hc A B C))
      (Parabolic.equivPrecomp (Parabolic.equivSymm eR)
        (reindex (R := F.Carrier) (finCongr (Nat.add_assoc a b c))).toMonoidHom))

/-- Standard quotients transport along an equivalence with a rank-cast representation. -/
theorem isStandardQuotient_iff_of_equiv_comp_reindex {a : T.Multisegment.{max uF uV, uF}}
    {n n' : ℕ} (h : n' = n)
    {X : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {Y : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier)}
    (e : letI := T.topology; Y.representation.Equiv
      (X.representation.comp (reindex (R := F.Carrier) (finCongr h)).toMonoidHom)) :
    IsStandardQuotient a Y ↔ IsStandardQuotient a X := by
  let := T.topology
  subst h
  have e' : Y.representation.Equiv X.representation := by
    rw [GeneralLinear.reindex_finCongr_rfl] at e
    exact e
  exact ⟨fun hY => hY.of_iso (SmoothRep.mkIso e'), fun hX => hX.of_iso (SmoothRep.mkIso e').symm⟩

end Associativity

section Precedence

/-- No precedence between the centered multisegments when the top center of the second lies
below the bottom center of the first plus one. -/
theorem not_precedes_of_top_lt {Γ Γ' : T.Segment.{uV, uF}} {c c' : ℝ} (hc : HasCenter Γ c)
    (hc' : HasCenter Γ' c') {k k' : ℕ}
    (h : c' + ((k' : ℝ) - 1) / 2 < c - ((k : ℝ) - 1) / 2 + 1) :
    ∀ Γ₁ ∈ spehSegmentMultisegment Γ k, ∀ Γ₂ ∈ spehSegmentMultisegment Γ' k',
      ¬ Γ₁.Precedes Γ₂ := by
  intro Γ₁ h₁ Γ₂ h₂
  obtain ⟨i, hi, hc₁⟩ := HasCenter.of_mem_spehSegmentMultisegment hc h₁
  obtain ⟨j, -, hc₂⟩ := HasCenter.of_mem_spehSegmentMultisegment hc' h₂
  apply HasCenter.not_precedes_of_lt hc₁ hc₂
  have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

/-- No precedence between the centered multisegments when twice the difference of the
centers is not an integer. -/
theorem not_precedes_of_not_int {Γ Γ' : T.Segment.{uV, uF}} {c c' : ℝ} (hc : HasCenter Γ c)
    (hc' : HasCenter Γ' c') {k k' : ℕ} (h : ∀ z : ℤ, 2 * (c - c') ≠ z) :
    ∀ Γ₁ ∈ spehSegmentMultisegment Γ k, ∀ Γ₂ ∈ spehSegmentMultisegment Γ' k',
      ¬ Γ₁.Precedes Γ₂ := by
  intro Γ₁ h₁ Γ₂ h₂ hp
  obtain ⟨i, -, rfl⟩ := mem_spehSegmentMultisegment h₁
  obtain ⟨j, -, rfl⟩ := mem_spehSegmentMultisegment h₂
  obtain ⟨-, m, hm⟩ := HasCenter.precedes (HasCenter.twist hc _) (HasCenter.twist hc' _) hp
  simp only [Segment.twist_length] at hm
  apply h ((k' : ℤ) - k - 2 * j + 2 * i - 2 * m - Γ'.length + Γ.length)
  push_cast
  linarith

end Precedence

section Induction

set_option maxHeartbeats 2000000 in
/-- The induction on `k + k'` behind `isStandardQuotient_prod`. -/
theorem isStandardQuotient_prod_aux (N : ℕ) :
    ∀ (k k' : ℕ), k + k' ≤ N → 0 < k → 0 < k' →
    ∀ (Γ Γ' : T.Segment.{max uF uV, uF})
      (γ : letI := T.topology
        SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier))
      (γ' : letI := T.topology
        SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ'.degree F.Carrier)),
      T.IsSegmentHead Γ γ → T.IsSegmentHead Γ' γ' →
    ∀ (c c' : ℝ), HasCenter Γ c → HasCenter Γ' c' → c' ≤ c →
    ∀ (n₁ n₂ : ℕ) (h₁ : 0 < n₁) (h₂ : 0 < n₂)
      (S : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₁ F.Carrier))
      (S' : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₂ F.Carrier)),
      (spehSegmentMultisegment Γ k).IsLanglandsHead S →
      (spehSegmentMultisegment Γ' k').IsLanglandsHead S' →
      IsStandardQuotient (spehSegmentMultisegment Γ k + spehSegmentMultisegment Γ' k')
        (prod T h₁ h₂ S S') := by
  induction N with
  | zero => intro k k' hN hk; omega
  | succ N ih =>
    intro k k' hN hk hk' Γ Γ' γ γ' hγ hγ' c c' hc hc' hcc n₁ n₂ h₁ h₂ S S' hS hS'
    let := T.topology
    by_cases hint : ∀ z : ℤ, 2 * (c - c') ≠ z
    · exact (isStandardQuotient_of_isLanglandsHead hS).prod h₁ h₂
        (isStandardQuotient_of_isLanglandsHead hS') (not_precedes_of_not_int hc hc' hint)
    push Not at hint
    obtain ⟨z, hz⟩ := hint
    by_cases heq : c = c'
    · subst heq
      exact isStandardQuotient_of_isLanglandsHead
        (isLanglandsHead_prod_of_isIrreducible h₁ h₂ hS hS'
          (prod_isIrreducible_of_hasCenter_eq hc hc' hk hk' h₁ h₂ hS hS'))
    have hgap : c' + 1 / 2 ≤ c := by
      have hlt : c' < c := lt_of_le_of_ne hcc (Ne.symm heq)
      have hz0 : (0 : ℝ) < z := by rw [← hz]; linarith
      have hz1 : (1 : ℤ) ≤ z := by
        have : (0 : ℤ) < z := by exact_mod_cast hz0
        omega
      have : (1 : ℝ) ≤ z := by exact_mod_cast hz1
      linarith
    by_cases htop : c' + ((k' : ℝ) - 1) / 2 < c + ((k : ℝ) - 1) / 2
    · -- peel the top segment of `S`
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        refine (isStandardQuotient_of_isLanglandsHead hS).prod h₁ h₂
          (isStandardQuotient_of_isLanglandsHead hS') (not_precedes_of_top_lt hc hc' ?_)
        push_cast at htop ⊢
        linarith
      have hm : 0 < j * Γ.degree := Nat.mul_pos hj Γ.degree_pos
      obtain ⟨DU, U, hDUm, hDU⟩ := SpehNeighborProduct.exists_isLanglandsHead.{uF, uV} F T
        (spehSegmentMultisegment (Γ.twist (-(1 / 2))) j) (n := j * Γ.degree)
        (spehSegmentMultisegment_degree _ _)
      have hU : (spehSegmentMultisegment (Γ.twist (-(1 / 2))) j).IsLanglandsHead U :=
        ⟨DU, hDUm, hDU⟩
      have hn₁ : Γ.degree + j * Γ.degree = n₁ := by
        rw [← degree_eq_of_isLanglandsHead hS, spehSegmentMultisegment_degree]
        ring
      subst hn₁
      obtain ⟨q₁, hq₁⟩ := exists_topStep Γ hc j hγ hm U hU S hS
      have hIH := ih j k' (by omega) hj hk' (Γ.twist (-(1 / 2))) Γ'
        (T.segmentFactor γ (-(1 / 2))) γ' (segmentFactor_isSegmentHead Γ hγ _) hγ'
        (c + -(1 / 2)) c' (HasCenter.twist hc _) hc' (by linarith) (j * Γ.degree) n₂ hm h₂
        U S' hU hS'
      have hδ := isStandardQuotient_single (segmentFactor_isSegmentHead Γ hγ ((j : ℝ) / 2))
      have hcomb := hδ.prod Γ.degree_pos (Nat.add_pos_left hm n₂) hIH (by
        intro Γ₁ h₁' Γ₂ h₂'
        rw [Multiset.mem_singleton] at h₁'
        subst h₁'
        have hc₁ := HasCenter.twist hc ((j : ℝ) / 2)
        rcases Multiset.mem_add.mp h₂' with h₂' | h₂'
        · obtain ⟨i, -, hc₂⟩ :=
            HasCenter.of_mem_spehSegmentMultisegment (HasCenter.twist hc (-(1 / 2))) h₂'
          apply HasCenter.not_precedes_of_lt hc₁ hc₂
          have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          linarith
        · obtain ⟨i, -, hc₂⟩ := HasCenter.of_mem_spehSegmentMultisegment hc' h₂'
          apply HasCenter.not_precedes_of_lt hc₁ hc₂
          have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          push_cast at htop
          linarith)
      have hassoc := (isStandardQuotient_iff_of_equiv_comp_reindex (Nat.add_assoc _ _ _)
        (prodAssocEquiv Γ.degree_pos hm h₂ (T.segmentFactor γ ((j : ℝ) / 2)) U S')).mpr hcomb
      have hfin := hassoc.of_surjective
        (prodMap (Nat.add_pos_left Γ.degree_pos (j * Γ.degree)) h₂ q₁ (Iso.refl S').hom)
        (prodMap_surjective _ _ _ _ hq₁ (surjective_hom_iso (Iso.refl S')))
      rw [← add_assoc, ← spehSegmentMultisegment_succ_top] at hfin
      exact hfin
    · -- peel the bottom segment of `S'`
      push Not at htop
      obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hj : 0 < j := by
        rcases Nat.eq_zero_or_pos j with hj | hj
        · subst hj
          push_cast at htop
          linarith
        · exact hj
      have hm : 0 < j * Γ'.degree := Nat.mul_pos hj Γ'.degree_pos
      obtain ⟨DU, U, hDUm, hDU⟩ := SpehNeighborProduct.exists_isLanglandsHead.{uF, uV} F T
        (spehSegmentMultisegment (Γ'.twist (1 / 2)) j) (n := j * Γ'.degree)
        (spehSegmentMultisegment_degree _ _)
      have hU : (spehSegmentMultisegment (Γ'.twist (1 / 2)) j).IsLanglandsHead U :=
        ⟨DU, hDUm, hDU⟩
      have hn₂ : j * Γ'.degree + Γ'.degree = n₂ := by
        rw [← degree_eq_of_isLanglandsHead hS', spehSegmentMultisegment_degree]
        ring
      subst hn₂
      obtain ⟨q₂, hq₂⟩ := exists_bottomStep Γ' hc' j hγ' hm U hU S' hS'
      have hIH := ih k j (by omega) hk hj Γ (Γ'.twist (1 / 2)) γ
        (T.segmentFactor γ' (1 / 2)) hγ (segmentFactor_isSegmentHead Γ' hγ' _)
        c (c' + 1 / 2) hc (HasCenter.twist hc' _) hgap n₁ (j * Γ'.degree) h₁ hm
        S U hS hU
      have hδ := isStandardQuotient_single
        (segmentFactor_isSegmentHead Γ' hγ' (-((j : ℝ) / 2)))
      have hcomb := hIH.prod (Nat.add_pos_left h₁ (j * Γ'.degree)) Γ'.degree_pos hδ (by
        intro Γ₁ h₁' Γ₂ h₂'
        rw [Multiset.mem_singleton] at h₂'
        subst h₂'
        have hc₂ := HasCenter.twist hc' (-((j : ℝ) / 2))
        rcases Multiset.mem_add.mp h₁' with h₁' | h₁'
        · obtain ⟨i, hi, hc₁⟩ := HasCenter.of_mem_spehSegmentMultisegment hc h₁'
          apply HasCenter.not_precedes_of_lt hc₁ hc₂
          have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
          push_cast at htop
          linarith
        · obtain ⟨i, hi, hc₁⟩ :=
            HasCenter.of_mem_spehSegmentMultisegment (HasCenter.twist hc' (1 / 2)) h₁'
          apply HasCenter.not_precedes_of_lt hc₁ hc₂
          have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
          linarith)
      have hassoc := (isStandardQuotient_iff_of_equiv_comp_reindex (Nat.add_assoc _ _ _)
        (prodAssocEquiv h₁ hm Γ'.degree_pos S U
          (T.segmentFactor γ' (-((j : ℝ) / 2))))).mp hcomb
      have hfin := hassoc.of_surjective
        (prodMap h₁ (Nat.add_pos_left hm Γ'.degree) (Iso.refl S).hom q₂)
        (prodMap_surjective _ _ _ _ (surjective_hom_iso (Iso.refl S)) hq₂)
      rw [add_assoc, ← spehSegmentMultisegment_succ'] at hfin
      exact hfin

/-- If `S` and `S'` are Langlands heads of the centered multisegments of segments `Γ`, `Γ'`
(of lengths `k`, `k'` and centers `c' ≤ c`), then `S × S'` is a quotient of a standard
module of the union of the two multisegments. -/
theorem isStandardQuotient_prod {Γ Γ' : T.Segment.{max uF uV, uF}}
    {γ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier)}
    {γ' : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ'.degree F.Carrier)}
    (hγ : T.IsSegmentHead Γ γ) (hγ' : T.IsSegmentHead Γ' γ')
    {c c' : ℝ} (hc : HasCenter Γ c) (hc' : HasCenter Γ' c') (hcc : c' ≤ c)
    {k k' : ℕ} (hk : 0 < k) (hk' : 0 < k') {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    {S : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₁ F.Carrier)}
    {S' : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₂ F.Carrier)}
    (hS : (spehSegmentMultisegment Γ k).IsLanglandsHead S)
    (hS' : (spehSegmentMultisegment Γ' k').IsLanglandsHead S') :
    IsStandardQuotient (spehSegmentMultisegment Γ k + spehSegmentMultisegment Γ' k')
      (prod T h₁ h₂ S S') :=
  isStandardQuotient_prod_aux (k + k') k k' le_rfl hk hk' Γ Γ' γ γ' hγ hγ' c c' hc hc' hcc
    n₁ n₂ h₁ h₂ S S' hS hS'

end Induction

end Langlands.Classification.SpehPair
