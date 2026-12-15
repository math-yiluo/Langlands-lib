import Langlands.Representation.Classification.SpehPairProducts

/-! The two Speh recurrences on Langlands heads of centered multisegments:
`ν^(k/2) δ × u[-1/2] ↠ u'` and `u[1/2] × ν^(-k/2) δ ↠ u'`, where `u` and `u'` are
Langlands heads of the centered multisegments of lengths `k` and `k + 1`. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Classification.SpehPair

open CategoryTheory GeneralLinear PadicField.TopologicalData SegmentCenter

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

section Multisegments

theorem spehSegmentMultisegment_twist (Γ : T.Segment.{uV, uF}) (k : ℕ) (x : ℝ) :
    (spehSegmentMultisegment Γ k).twist x = spehSegmentMultisegment (Γ.twist x) k := by
  unfold spehSegmentMultisegment Multisegment.twist
  simp only [Multiset.map_coe, List.map_ofFn]
  apply congrArg (fun f : Fin k → T.Segment.{uV,uF} =>
    (List.ofFn f : Multiset (T.Segment.{uV,uF})))
  funext i
  dsimp only [Function.comp_apply]
  rw [Segment.twist_twist, Segment.twist_twist, add_comm]

theorem mem_spehSegmentMultisegment {Γ Γ' : T.Segment.{uV, uF}} {k : ℕ}
    (h : Γ' ∈ spehSegmentMultisegment Γ k) :
    ∃ i : ℕ, i < k ∧ Γ' = Γ.twist (((k : ℝ) - 1) / 2 - i) := by
  unfold spehSegmentMultisegment at h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp h)
  exact ⟨i, i.isLt, rfl⟩

theorem HasCenter.of_mem_spehSegmentMultisegment {Γ Γ' : T.Segment.{uV, uF}} {c : ℝ} {k : ℕ}
    (hc : HasCenter Γ c) (h : Γ' ∈ spehSegmentMultisegment Γ k) :
    ∃ i : ℕ, i < k ∧ HasCenter Γ' (c + (((k : ℝ) - 1) / 2 - i)) := by
  obtain ⟨i, hi, rfl⟩ := mem_spehSegmentMultisegment h
  exact ⟨i, hi, HasCenter.twist hc _⟩

/-- Removing the smallest centered exponent gives the positive half-twist recurrence. -/
theorem spehSegmentMultisegment_succ' (Γ : T.Segment.{uV, uF}) (k : ℕ) :
    spehSegmentMultisegment Γ (k + 1) =
      spehSegmentMultisegment (Γ.twist (1 / 2)) k + {Γ.twist (-((k : ℝ) / 2))} := by
  unfold spehSegmentMultisegment
  rw [List.ofFn_succ', List.concat_eq_append, ← Multiset.coe_add]
  apply congrArg₂ (· + ·)
  · apply congrArg (fun f : Fin k → T.Segment.{uV,uF} =>
      (List.ofFn f : Multiset (T.Segment.{uV,uF})))
    funext i
    rw [Segment.twist_twist]
    apply congrArg (fun t : ℝ => Γ.twist t)
    simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  · change ({Γ.twist _} : Multiset _) = {Γ.twist _}
    apply congrArg (fun t : ℝ => ({Γ.twist t} : Multiset (T.Segment.{uV,uF})))
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring

theorem spehSegmentMultisegment_succ_top (Γ : T.Segment.{uV, uF}) (k : ℕ) :
    spehSegmentMultisegment Γ (k + 1) =
      {Γ.twist ((k : ℝ) / 2)} + spehSegmentMultisegment (Γ.twist (-(1 / 2))) k := by
  rw [spehSegmentMultisegment_succ, spehSegmentMultisegment_twist]

end Multisegments

section Surjection

set_option maxHeartbeats 1000000 in
/-- If `E` and `D` are precedence-compatible data of segment heads with `E.induced ↠ A`
and `D.induced ↠ B` for irreducible `A`, `B`, then `A × B` surjects onto every
Langlands head of the union of their multisegments. -/
theorem exists_prod_surjective_of_pairDatum {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (E : T.SegmentProductDatum.{max uF uV, uF} a) (D : T.SegmentProductDatum.{max uF uV, uF} b)
    (hE : E.HasSegmentHeads) (hD : D.HasSegmentHeads)
    (ho : (pairDatum ha hb E D).IsPrecedenceOrdered)
    {A : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier)}
    {B : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier)}
    (hA : letI := T.topology; A.IsIrreducible) (hB : letI := T.topology; B.IsIrreducible)
    (qA : E.induced ⟶ A) (hqA : letI := T.topology; Function.Surjective (SmoothRep.hom qA))
    (qB : D.induced ⟶ B) (hqB : letI := T.topology; Function.Surjective (SmoothRep.hom qB))
    (S : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + b) F.Carrier))
    (hS : (E.multisegment + D.multisegment).IsLanglandsHead S) :
    letI := T.topology
    ∃ q : prod T ha hb A B ⟶ S, Function.Surjective (SmoothRep.hom q) := by
  let := T.topology
  obtain ⟨D'', hD''m, hD''o, hD''h, hD''head⟩ := hS
  obtain ⟨e⟩ := orderedSegmentHeadProductIndependence.{uF, uV} F T (a + b)
    (pairDatum ha hb E D) D'' ho hD''o (pairDatum_hasSegmentHeads ha hb hE hD) hD''h
    ((pairDatum_multisegment ha hb E D).trans hD''m.symm)
  let f : D''.induced ⟶ prod T ha hb A B :=
    e.inv ≫ (pairDatumInducedIso ha hb E D).hom ≫ prodMap ha hb qA qB
  have hf : Function.Surjective (SmoothRep.hom f) := by
    have h₁ : Function.Surjective (SmoothRep.hom e.inv) :=
      (SmoothRep.equivOfIso e.symm).surjective
    have h₂ : Function.Surjective (SmoothRep.hom (pairDatumInducedIso ha hb E D).hom) :=
      (SmoothRep.equivOfIso (pairDatumInducedIso ha hb E D)).surjective
    simp only [f, SmoothRep.hom_comp]
    exact ((prodMap_surjective ha hb qA qB hqA hqB).comp h₂).comp h₁
  have : Nontrivial (prod T ha hb A B) :=
    prod_nontrivial (T := T) ha hb (nontrivial_of_isIrreducible hA)
      (nontrivial_of_isIrreducible hB)
  obtain ⟨C, hC, r, hr⟩ := SegmentHeadSupport.exists_irreducible_quotient
    (prod_hasFiniteLength ha hb hA hB)
  obtain ⟨e'⟩ := hD''head.nonempty_equiv_of_quotient_of_surjective (SmoothRep.hom f) hf hC
    (SmoothRep.hom r) hr
  refine ⟨r ≫ (SmoothRep.mkIso e').hom, ?_⟩
  exact (SmoothRep.equivOfIso (SmoothRep.mkIso e')).surjective.comp hr

end Surjection

section Steps

theorem singleDatum_isPrecedenceOrdered (Γ : T.Segment.{uV, uF})
    (A : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier)) :
    (singleDatum Γ A).IsPrecedenceOrdered := by
  intro i j hij
  exact absurd hij (by
    rw [Fin.lt_def]
    have h1 : (singleDatum Γ A).length = 1 := rfl
    have := i.isLt
    have := j.isLt
    omega)

theorem segmentFactor_isSegmentHead (Γ : T.Segment.{max uF uV, uF})
    {γ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier)}
    (hγ : T.IsSegmentHead Γ γ) (x : ℝ) :
    T.IsSegmentHead (Γ.twist x) (T.segmentFactor γ x) :=
  (segmentConstituentRealTwistCompatibility.{uF, max uF uV} F T Γ x γ).2.1.mp hγ

set_option maxHeartbeats 1000000 in
/-- The top Speh recurrence: `ν^(k/2) γ × u ↠ u'` for Langlands heads `u` of the
centered multisegment of `ν^(-1/2) Γ` of length `k` and `u'` of that of `Γ` of length
`k + 1`, where `γ` is the special head of `Γ`. -/
theorem exists_topStep (Γ : T.Segment.{max uF uV, uF}) {c : ℝ} (hc : HasCenter Γ c) (k : ℕ)
    {γ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier)}
    (hγ : T.IsSegmentHead Γ γ) {m : ℕ} (hm : 0 < m)
    (U : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier))
    (hU : (spehSegmentMultisegment (Γ.twist (-(1 / 2))) k).IsLanglandsHead U)
    (U' : letI := T.topology;
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (Γ.degree + m) F.Carrier))
    (hU' : (spehSegmentMultisegment Γ (k + 1)).IsLanglandsHead U') :
    letI := T.topology
    ∃ q : prod T Γ.degree_pos hm (T.segmentFactor γ ((k : ℝ) / 2)) U ⟶ U',
      Function.Surjective (SmoothRep.hom q) := by
  let := T.topology
  obtain ⟨Dk, hDkm, hDko, hDkh, hDkhead⟩ := hU
  let E := singleDatum (Γ.twist ((k : ℝ) / 2)) (T.segmentFactor γ ((k : ℝ) / 2))
  have hEh : E.HasSegmentHeads := fun _ => segmentFactor_isSegmentHead Γ hγ _
  have ho : (pairDatum Γ.degree_pos hm E Dk).IsPrecedenceOrdered := by
    apply pairDatum_isPrecedenceOrdered _ _ (singleDatum_isPrecedenceOrdered _ _) hDko
    intro i j
    have hmem : Dk.segments j ∈ spehSegmentMultisegment (Γ.twist (-(1 / 2))) k := by
      rw [← hDkm]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    obtain ⟨i', -, hi'⟩ :=
      HasCenter.of_mem_spehSegmentMultisegment (HasCenter.twist hc (-(1 / 2))) hmem
    apply HasCenter.not_precedes_of_lt (HasCenter.twist hc ((k : ℝ) / 2)) hi'
    have : (0 : ℝ) ≤ i' := Nat.cast_nonneg i'
    linarith
  obtain ⟨qk, hqk, -⟩ := hDkhead.2
  have hirrU : U.IsIrreducible := hDkhead.1
  have hirrγ : (T.segmentFactor γ ((k : ℝ) / 2)).IsIrreducible :=
    (segmentFactor_isSegmentHead Γ hγ _).isIrreducible
  let qA : E.induced ⟶ T.segmentFactor γ ((k : ℝ) / 2) :=
    (singleDatumInducedIso (Γ.twist ((k : ℝ) / 2)) (T.segmentFactor γ ((k : ℝ) / 2))).hom
  have hqA : Function.Surjective (SmoothRep.hom qA) :=
    (SmoothRep.equivOfIso
      (singleDatumInducedIso (Γ.twist ((k : ℝ) / 2)) (T.segmentFactor γ ((k : ℝ) / 2)))).surjective
  let qB : Dk.induced ⟶ U := SmoothRep.ofHom qk
  have hqB : Function.Surjective (SmoothRep.hom qB) := hqk
  have hS : (E.multisegment + Dk.multisegment).IsLanglandsHead U' := by
    show ({Γ.twist ((k : ℝ) / 2)} + Dk.multisegment).IsLanglandsHead U'
    rw [hDkm, ← spehSegmentMultisegment_succ_top]
    exact hU'
  exact exists_prod_surjective_of_pairDatum Γ.degree_pos hm E Dk hEh hDkh ho hirrγ hirrU
    qA hqA qB hqB U' hS

set_option maxHeartbeats 1000000 in
/-- The bottom Speh recurrence: `u × ν^(-k/2) γ ↠ u'` for Langlands heads `u` of the
centered multisegment of `ν^(1/2) Γ` of length `k` and `u'` of that of `Γ` of length
`k + 1`. -/
theorem exists_bottomStep (Γ : T.Segment.{max uF uV, uF}) {c : ℝ} (hc : HasCenter Γ c) (k : ℕ)
    {γ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier)}
    (hγ : T.IsSegmentHead Γ γ) {m : ℕ} (hm : 0 < m)
    (U : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier))
    (hU : (spehSegmentMultisegment (Γ.twist (1 / 2)) k).IsLanglandsHead U)
    (U' : letI := T.topology;
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + Γ.degree) F.Carrier))
    (hU' : (spehSegmentMultisegment Γ (k + 1)).IsLanglandsHead U') :
    letI := T.topology
    ∃ q : prod T hm Γ.degree_pos U (T.segmentFactor γ (-((k : ℝ) / 2))) ⟶ U',
      Function.Surjective (SmoothRep.hom q) := by
  let := T.topology
  obtain ⟨Dk, hDkm, hDko, hDkh, hDkhead⟩ := hU
  let E := singleDatum (Γ.twist (-((k : ℝ) / 2))) (T.segmentFactor γ (-((k : ℝ) / 2)))
  have hEh : E.HasSegmentHeads := fun _ => segmentFactor_isSegmentHead Γ hγ _
  have ho : (pairDatum hm Γ.degree_pos Dk E).IsPrecedenceOrdered := by
    apply pairDatum_isPrecedenceOrdered _ _ hDko (singleDatum_isPrecedenceOrdered _ _)
    intro j i
    have hmem : Dk.segments j ∈ spehSegmentMultisegment (Γ.twist (1 / 2)) k := by
      rw [← hDkm]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    obtain ⟨i', hi'k, hi'⟩ :=
      HasCenter.of_mem_spehSegmentMultisegment (HasCenter.twist hc (1 / 2)) hmem
    apply HasCenter.not_precedes_of_lt hi' (HasCenter.twist hc (-((k : ℝ) / 2)))
    have : (i' : ℝ) + 1 ≤ k := by exact_mod_cast hi'k
    linarith
  obtain ⟨qk, hqk, -⟩ := hDkhead.2
  have hirrU : U.IsIrreducible := hDkhead.1
  have hirrγ : (T.segmentFactor γ (-((k : ℝ) / 2))).IsIrreducible :=
    (segmentFactor_isSegmentHead Γ hγ _).isIrreducible
  let qA : E.induced ⟶ T.segmentFactor γ (-((k : ℝ) / 2)) :=
    (singleDatumInducedIso (Γ.twist (-((k : ℝ) / 2))) (T.segmentFactor γ (-((k : ℝ) / 2)))).hom
  have hqA : Function.Surjective (SmoothRep.hom qA) :=
    (SmoothRep.equivOfIso (singleDatumInducedIso (Γ.twist (-((k : ℝ) / 2)))
      (T.segmentFactor γ (-((k : ℝ) / 2))))).surjective
  let qB : Dk.induced ⟶ U := SmoothRep.ofHom qk
  have hqB : Function.Surjective (SmoothRep.hom qB) := hqk
  have hS : (Dk.multisegment + E.multisegment).IsLanglandsHead U' := by
    show (Dk.multisegment + {Γ.twist (-((k : ℝ) / 2))}).IsLanglandsHead U'
    rw [hDkm, ← spehSegmentMultisegment_succ']
    exact hU'
  exact exists_prod_surjective_of_pairDatum hm Γ.degree_pos Dk E hDkh hEh ho hirrU hirrγ
    qB hqB qA hqA U' hS

end Steps

end Langlands.Classification.SpehPair
