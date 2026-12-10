import Langlands.Representation.Classification.IrreducibleLanglandsHeadProductProof
import Langlands.Representation.Classification.MultisegmentConstituentRealTwistCompatibilityProof
import Langlands.Representation.Classification.MultisegmentHeadExhaustionProof
import Langlands.Representation.Classification.OrderedSegmentSquareIntegrableConversionProof
import Langlands.Representation.Classification.SegmentSpecialConstituentExistenceProof
import Langlands.Representation.Classification.TadicSocleIndependence
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof
import Langlands.Representation.RankinSelberg.SegmentHeadAnalyticLProduct
import Langlands.Representation.RankinSelberg.SquareIntegrableDataLFactorProof
import Langlands.Representation.RankinSelberg.SquareIntegrableDataPoleOrder
import Langlands.Representation.Classification.MultisegmentConstituentContragredientProof
import Langlands.Representation.Classification.CuspidalProductContragredient
import Langlands.Representation.NormalizedIntertwining.SubblockNormalizedComparison

/-!
# Pair denominators of heads of twisted products

If `J_i` is the Langlands quotient attached to the multisegment `∑_k a_{i,k}[v_{i,k}]`
whenever `a_{i,k}` is the multisegment of `δ_{i,k}`, then the Rankin–Selberg denominator of
`(J_i, J_j^∨)` is the product of the denominators of `(δ_{i,a}, δ_{j,b}^∨)` at the shifted
parameters: both sides are products over pairs of segments of the two multisegments
(Jacquet–Piatetski-Shapiro–Shalika, as recorded in the Library by
`squareIntegrableDataLFactor`), and the contragredient dualizes each segment.
-/

noncomputable section

open CategoryTheory
open scoped BigOperators

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis Classification PadicField.TopologicalData Polynomial
  RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

local notation "T" => F.canonicalTopologicalData

private theorem canonical_isSegmentHead (Δ : Segment.{max uF uV, uF} T) :
    (T).IsSegmentHead Δ ((T).segmentHead Δ) := by
  obtain ⟨_, h, _⟩ := segmentSpecialConstituentExistence.{uF, max uF uV} F T Δ
  exact h.isSegmentHead_segmentHead

private theorem exists_rankLPolynomial_of_essentiallySquareIntegrable {n t : ℕ}
    (hn : 0 < n) (ht : 0 < t)
    (π : letI := (T).topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (ρ : letI := (T).topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier))
    (hπ : letI := (T).topology; Representation.IsIrreducible π.representation)
    (hρ : letI := (T).topology; Representation.IsIrreducible ρ.representation)
    (hπs : letI := (T).topology; (T).IsEssentiallySquareIntegrable π.representation)
    (hρs : letI := (T).topology; (T).IsEssentiallySquareIntegrable ρ.representation) :
    letI := (T).topology
    ∃ P : ℂ[X], IsPadicRankLPolynomial F ψ ν.val π.representation ρ.representation P := by
  let := (T).topology
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  let d := SquareIntegrableLanglandsDatum.single hn π hπ hπs
  let e := SquareIntegrableLanglandsDatum.single ht ρ hρ hρs
  have hd : d.IsLanglandsQuotient π :=
    SquareIntegrableLanglandsDatum.single_isLanglandsQuotient hn π hπ hπs π
      (Representation.Equiv.refl _)
  have he : e.IsLanglandsQuotient ρ :=
    SquareIntegrableLanglandsDatum.single_isLanglandsQuotient ht ρ hρ hρs ρ
      (Representation.Equiv.refl _)
  obtain ⟨_, Q, _, hQ, _⟩ := squareIntegrableDataLFactor.{uF, max uF uV, max uF uV}
    p F ψ ν r s d e π ρ hd he
  exact ⟨Q ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩, hQ _ _⟩

private theorem exists_segmentPairPolynomial (Δ Γ : Segment.{max uF uV, uF} T) :
    letI := (T).topology
    ∃ P : ℂ[X], IsPadicRankLPolynomial F ψ ν.val
      ((T).segmentHead Δ).representation ((T).segmentHead Γ).representation P := by
  let := (T).topology
  have hΔ := canonical_isSegmentHead F Δ
  have hΓ := canonical_isSegmentHead F Γ
  exact exists_rankLPolynomial_of_essentiallySquareIntegrable F ψ ν Δ.degree_pos Γ.degree_pos
    ((T).segmentHead Δ) ((T).segmentHead Γ) hΔ.isIrreducible hΓ.isIrreducible
    (segmentSpecialEssentialSquareIntegrability.{uF, max uF uV} F T
      Δ _ hΔ.isSegmentQuotient)
    (segmentSpecialEssentialSquareIntegrability.{uF, max uF uV} F T
      Γ _ hΓ.isSegmentQuotient)

private def segmentPairPolynomial (Δ Γ : Segment.{max uF uV, uF} T) : ℂ[X] :=
  (exists_segmentPairPolynomial F ψ ν Δ Γ).choose

private theorem segmentPairPolynomial_spec (Δ Γ : Segment.{max uF uV, uF} T) :
    letI := (T).topology
    IsPadicRankLPolynomial F ψ ν.val ((T).segmentHead Δ).representation
      ((T).segmentHead Γ).representation (segmentPairPolynomial.{uF, uV} F ψ ν Δ Γ) := by
  simpa only [segmentPairPolynomial] using
    (exists_segmentPairPolynomial.{uF, uV} F ψ ν Δ Γ).choose_spec

set_option maxHeartbeats 1500000 in
private theorem eq_segmentPairPolynomial_of_iso (Δ Γ : Segment.{max uF uV, uF} T)
    (π : letI := (T).topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (ρ : letI := (T).topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier))
    (hπ : (T).IsSegmentHead Δ π) (hρ : (T).IsSegmentHead Γ ρ)
    {n t : ℕ} (hn : Δ.degree = n) (ht : Γ.degree = t)
    (π' : letI := (T).topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (ρ' : letI := (T).topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier))
    (e : letI := (T).topology; (hn ▸ π) ≅ π')
    (f : letI := (T).topology; (ht ▸ ρ) ≅ ρ')
    {P : ℂ[X]}
    (hP : letI := (T).topology; IsPadicRankLPolynomial F ψ ν.val π'.representation ρ'.representation P) :
    P = segmentPairPolynomial F ψ ν Δ Γ := by
  let := (T).topology
  subst n t
  obtain ⟨e'⟩ := hπ.nonempty_iso_segmentHead
  obtain ⟨f'⟩ := hρ.nonempty_iso_segmentHead
  exact ((IsPadicRankLPolynomial.congr_equiv (SmoothRep.equivOfIso (e.symm ≪≫ e'))
    (SmoothRep.equivOfIso (f.symm ≪≫ f'))).mp hP).unique (segmentPairPolynomial_spec F ψ ν Δ Γ)

private def multisegmentPairPolynomial (a b : Multisegment.{max uF uV, uF} T) : ℂ[X] :=
  (a.map fun Δ => (b.map (segmentPairPolynomial F ψ ν Δ)).prod).prod

private theorem multisegmentPairPolynomial_ofFn {r t : ℕ}
    (Δ : Fin r → Segment.{max uF uV, uF} T) (Γ : Fin t → Segment.{max uF uV, uF} T) :
    multisegmentPairPolynomial F ψ ν (List.ofFn Δ) (List.ofFn Γ) =
      ∏ i, ∏ j, segmentPairPolynomial F ψ ν (Δ i) (Γ j) := by
  simp only [multisegmentPairPolynomial, Multiset.map_coe, Multiset.prod_coe,
    List.map_ofFn, List.prod_ofFn, Function.comp_apply]

set_option maxHeartbeats 1500000 in
/-- The certified Langlands pair polynomial is the product over occurrences
of segment heads in the two multisegments. -/
private theorem eq_multisegmentPairPolynomial {n t : ℕ}
    (π : letI := (T).topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (ρ : letI := (T).topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier))
    {a b : Multisegment.{max uF uV, uF} T} (hπ : a.IsLanglandsHead π) (hρ : b.IsLanglandsHead ρ)
    {P : ℂ[X]} (hP : IsBlockPairLPolynomial.{uF, uV} F ψ ν π ρ P) :
    P = multisegmentPairPolynomial F ψ ν a b := by
  let := (T).topology
  cases n with
  | zero => exact False.elim hP
  | succ n =>
    cases t with
    | zero => exact False.elim hP
    | succ t =>
      obtain ⟨d, rfl, hod, hsd, hd⟩ := hπ
      obtain ⟨e, rfl, hoe, hse, he⟩ := hρ
      obtain ⟨d', ⟨ed⟩, p, hpd⟩ :=
        orderedSegmentSquareIntegrableConversion.{uF, uV} F T _ (Nat.succ_pos n) d hod hsd
      obtain ⟨e', ⟨ee⟩, q, hqe⟩ :=
        orderedSegmentSquareIntegrableConversion.{uF, uV} F T _ (Nat.succ_pos t) e hoe hse
      obtain ⟨b₁, E₁, hd'⟩ := d'.exists_withBlocks_isLanglandsQuotient.{uF, uV}
        (π := π) (IsIrreducibleQuotient.of_equiv (SmoothRep.equivOfIso ed)
          ⟨hd.1, hd.2.choose, hd.2.choose_spec.1⟩)
      obtain ⟨b₂, E₂, he'⟩ := e'.exists_withBlocks_isLanglandsQuotient.{uF, uV}
        (π := ρ) (IsIrreducibleQuotient.of_equiv (SmoothRep.equivOfIso ee)
          ⟨he.1, he.2.choose, he.2.choose_spec.1⟩)
      obtain ⟨P₀, Q, hP₀, hQ, hPQ⟩ := squareIntegrableDataLFactor.{uF, uV, uV}
        _ F ψ ν n t _ _ π ρ hd' he'
      have hcert : IsLanglandsPairLPolynomial.{uF, uV, uV} F ψ ν.val π ρ P := hP
      have hpq (i : Fin d.length) (j : Fin e.length) :
          Q (p i) (q j) = segmentPairPolynomial F ψ ν (d.segments i) (e.segments j) := by
        obtain ⟨hi, ⟨ei⟩⟩ := hpd i
        obtain ⟨hj, ⟨ej⟩⟩ := hqe j
        exact eq_segmentPairPolynomial_of_iso F ψ ν _ _ _ _ (hsd i) (hse j)
          hi hj _ _ ei ej
          ((IsPadicRankLPolynomial.congr_equiv (E₁ (p i)).symm (E₂ (q j)).symm).mp (hQ _ _))
      rw [hcert.unique hP₀, hPQ]
      change (∏ i, ∏ j, Q i j) =
        multisegmentPairPolynomial F ψ ν (List.ofFn d.segments) (List.ofFn e.segments)
      rw [multisegmentPairPolynomial_ofFn F ψ ν]
      refine (Fintype.prod_equiv p (fun i => ∏ j, Q (p i) j) _ (fun _ => rfl)).symm.trans ?_
      exact Finset.prod_congr rfl fun i _ =>
        (Fintype.prod_equiv q (fun j => Q (p i) (q j)) _ (fun _ => rfl)).symm.trans
          (Finset.prod_congr rfl fun j _ => hpq i j)

set_option maxHeartbeats 1500000 in
private theorem eval_segmentPairPolynomial_twist (Δ Γ : Segment.{max uF uV, uF} T)
    (x y : ℝ) (z : ℂ) :
    (segmentPairPolynomial.{uF, uV} F ψ ν (Δ.twist x) (Γ.twist y)).eval
        (spectralPoint (T).residueCardinality z) =
      (segmentPairPolynomial.{uF, uV} F ψ ν Δ Γ).eval
        (spectralPoint (T).residueCardinality (z + (x : ℂ) + (y : ℂ))) := by
  let := (T).topology
  have hΔ := (segmentConstituentRealTwistCompatibility.{uF, max uF uV} F T Δ x
    ((T).segmentHead Δ)).2.1.mp (canonical_isSegmentHead F Δ)
  have hΓ := (segmentConstituentRealTwistCompatibility.{uF, max uF uV} F T Γ y
    ((T).segmentHead Γ)).2.1.mp (canonical_isSegmentHead F Γ)
  obtain ⟨e⟩ := hΔ.nonempty_iso_segmentHead
  obtain ⟨f⟩ := hΓ.nonempty_iso_segmentHead
  have h := (IsPadicRankLPolynomial.congr_equiv (SmoothRep.equivOfIso e)
    (SmoothRep.equivOfIso f)).mp
      ((segmentPairPolynomial_spec.{uF, uV} F ψ ν Δ Γ).twist_real F ψ ν x y)
  rw [(segmentPairPolynomial_spec.{uF, uV} F ψ ν (Δ.twist x) (Γ.twist y)).unique h,
    realTwistPolynomial_eval_spectral, realTwistPolynomial_eval_spectral]
  rw [show z + (y : ℂ) + (x : ℂ) = z + (x : ℂ) + (y : ℂ) by ring]

private theorem eval_multisegmentPairPolynomial_twist
    (a b : Multisegment.{max uF uV, uF} T) (x y : ℝ) (z : ℂ) :
    (multisegmentPairPolynomial.{uF, uV} F ψ ν (a.twist x) (b.twist y)).eval
        (spectralPoint (T).residueCardinality z) =
      (multisegmentPairPolynomial.{uF, uV} F ψ ν a b).eval
        (spectralPoint (T).residueCardinality (z + (x : ℂ) + (y : ℂ))) := by
  simp only [multisegmentPairPolynomial, Multisegment.twist, eval_multiset_prod,
    Multiset.map_map, Function.comp_apply, eval_segmentPairPolynomial_twist]

private theorem multisegmentPairPolynomial_flip (a b : Multisegment.{max uF uV, uF} T) :
    multisegmentPairPolynomial.{uF, uV} F ψ ν a b =
      (b.map fun Γ => (a.map fun Δ => segmentPairPolynomial.{uF, uV} F ψ ν Δ Γ).prod).prod :=
  Multiset.prod_map_prod_map a b

private theorem multisegmentPairPolynomial_sum_left {I : Type*} (s : Finset I)
    (a : I → Multisegment.{max uF uV, uF} T) (b : Multisegment.{max uF uV, uF} T) :
    multisegmentPairPolynomial.{uF, uV} F ψ ν (∑ i ∈ s, a i) b =
      ∏ i ∈ s, multisegmentPairPolynomial.{uF, uV} F ψ ν (a i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multisegmentPairPolynomial]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
    simp only [multisegmentPairPolynomial, Multiset.map_add, Multiset.prod_add]

private theorem multisegmentPairPolynomial_sum_right {I : Type*} (s : Finset I)
    (a : Multisegment.{max uF uV, uF} T) (b : I → Multisegment.{max uF uV, uF} T) :
    multisegmentPairPolynomial.{uF, uV} F ψ ν a (∑ j ∈ s, b j) =
      ∏ j ∈ s, multisegmentPairPolynomial.{uF, uV} F ψ ν a (b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multisegmentPairPolynomial_flip F ψ ν]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, ← ih]
    simp only [multisegmentPairPolynomial_flip F ψ ν, Multiset.map_add, Multiset.prod_add]


private theorem segment_dual_twist (x : ℝ) (Δ : Segment.{max uF uV, uF} T) :
    (Δ.twist x).dual = Δ.dual.twist (-x) := by
  have hb : (Δ.twist x).dual.base = (Δ.dual.twist (-x)).base := by
    change CuspidalProductContragredient.dualDatum (Δ.twist x).last =
      (CuspidalProductContragredient.dualDatum Δ.last).twist (-x)
    rw [← CuspidalProductContragredient.dualDatum_twist]
    congr 1
    simp only [Segment.last, Segment.member_twist, Segment.twist_length]
  cases Δ
  simp only [Segment.dual, Segment.twist, Segment.mk.injEq] at hb ⊢
  exact ⟨hb, trivial⟩

private theorem multisegment_dual_twist (x : ℝ) (a : Multisegment.{max uF uV, uF} T) :
    (a.twist x).map Segment.dual = Multisegment.twist (-x) (a.map Segment.dual) := by
  simp only [Multisegment.twist, Multiset.map_map, Function.comp_def]
  exact Multiset.map_congr rfl fun Δ _ => segment_dual_twist.{uF, uV} F x Δ

private theorem multisegment_dual_sum {I : Type*} (s : Finset I)
    (a : I → Multisegment.{max uF uV, uF} T) :
    (∑ i ∈ s, a i).map Segment.dual = ∑ i ∈ s, (a i).map Segment.dual :=
  map_sum (Multiset.mapAddMonoidHom Segment.dual) a s

set_option maxHeartbeats 2000000 in
/-- If the multisegment of each block `J_i` is the sum of the multisegments of the blocks
`δ_{i,k}` twisted by `v_{i,k}`, the pair denominators of `J` are the products of the pair
denominators of the refined blocks at the shifted parameters. -/
theorem hasRefinedPairPolynomials_of_isLanglandsHead {N : ℕ} {B : BlockShape N}
    {S : BlockRefinement B} {J : Blocks.{uF, max uF uV} T B}
    {δ : ∀ i, Blocks.{uF, max uF uV} T (S i)} {v : ∀ i, Fin (S i).length → ℝ}
    (hδ : ∀ i k, letI := (T).topology; Representation.IsIrreducible (δ i k).representation)
    (hHead : ∀ i (a : Fin (S i).length → Multisegment.{max uF uV, uF} T),
      (∀ k, (a k).IsLanglandsHead (δ i k)) → (∑ k, (a k).twist (v i k)).IsLanglandsHead (J i)) :
    HasRefinedPairPolynomials.{uF, uV} F ψ ν B S J δ v := by
  let := (T).topology
  intro i j P Q hP hQ z
  choose a ha using fun k => multisegmentHeadExhaustion.{uF, uV} F T _ (δ i k) (hδ i k)
  choose b hb using fun l => multisegmentHeadExhaustion.{uF, uV} F T _ (δ j l) (hδ j l)
  have hJi := hHead i a fun k => (ha k).2
  have hJj := (hHead j b fun l => (hb l).2).contragredient (B.positive j)
  have hsum : ∑ l, ((b l).twist (v j l)).map Segment.dual =
      ∑ l, Multisegment.twist (-v j l) ((b l).map Segment.dual) :=
    Finset.sum_congr rfl fun l _ => multisegment_dual_twist.{uF, uV} F (v j l) (b l)
  rw [multisegment_dual_sum, hsum] at hJj
  have hb' (l : Fin (S j).length) := ((hb l).2).contragredient ((S j).positive l)
  rw [eq_multisegmentPairPolynomial F ψ ν _ _ hJi hJj hP,
    multisegmentPairPolynomial_sum_left F ψ ν]
  simp_rw [multisegmentPairPolynomial_sum_right F ψ ν, eval_prod,
    eval_multisegmentPairPolynomial_twist,
    ← eq_multisegmentPairPolynomial F ψ ν _ _ (ha _).2 (hb' _) (hQ _ _)]
  refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l _ => ?_
  congr 2
  push_cast
  ring

/-- The same, from one family of multisegment parameters of the inner blocks for each block
whose twisted sum is a parameter of the block. -/
theorem hasRefinedPairPolynomials_of_exists_isLanglandsHead {N : ℕ} {B : BlockShape N}
    {S : BlockRefinement B} {J : Blocks.{uF, max uF uV} T B}
    {δ : ∀ i, Blocks.{uF, max uF uV} T (S i)} {v : ∀ i, Fin (S i).length → ℝ}
    (hHead : ∀ i, ∃ a : Fin (S i).length → Multisegment.{max uF uV, uF} T,
      (∀ k, (a k).IsLanglandsHead (δ i k)) ∧ (∑ k, (a k).twist (v i k)).IsLanglandsHead (J i)) :
    HasRefinedPairPolynomials.{uF, uV} F ψ ν B S J δ v := by
  let := (T).topology
  intro i j P Q hP hQ z
  obtain ⟨a, ha, hJi⟩ := hHead i
  obtain ⟨b, hb, hJj⟩ := hHead j
  have hJj := hJj.contragredient (B.positive j)
  have hsum : ∑ l, ((b l).twist (v j l)).map Segment.dual =
      ∑ l, Multisegment.twist (-v j l) ((b l).map Segment.dual) :=
    Finset.sum_congr rfl fun l _ => multisegment_dual_twist.{uF, uV} F (v j l) (b l)
  rw [multisegment_dual_sum, hsum] at hJj
  have hb' (l : Fin (S j).length) := (hb l).contragredient ((S j).positive l)
  rw [eq_multisegmentPairPolynomial F ψ ν _ _ hJi hJj hP,
    multisegmentPairPolynomial_sum_left F ψ ν]
  simp_rw [multisegmentPairPolynomial_sum_right F ψ ν, eval_prod,
    eval_multisegmentPairPolynomial_twist,
    ← eq_multisegmentPairPolynomial F ψ ν _ _ (ha _) (hb' _) (hQ _ _)]
  refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l _ => ?_
  congr 2
  push_cast
  ring

end Langlands.NormalizedIntertwining
