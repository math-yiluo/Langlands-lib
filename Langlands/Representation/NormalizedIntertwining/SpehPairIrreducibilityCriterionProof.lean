import Langlands.Representation.NormalizedIntertwining.SpehPairOperatorSide
import Langlands.Representation.NormalizedIntertwining.SpehBlockImage
import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.CocycleProof
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImageReduction
import Langlands.Representation.Classification.SpehPairComplexTwist
import Langlands.Representation.Classification.SpehMultisegmentAdapters

/-!
# Irreducibility of two Speh blocks from holomorphy of both operators

MW §I.5, Lemma (ii), the implication "⇐", over a `p`-adic field. The centered exponents
of each block lie in the strict chamber for the Langlands quotient image theorem.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.SpehPairAssembly

open _root_.CategoryTheory GeneralLinear HarmonicAnalysis PadicField.TopologicalData
  Classification Classification.SegmentCenter

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- A segment whose head is a unitarizable representation, read through a degree cast, has
center `0`. -/
theorem hasCenter_zero_of_cast {T : F.TopologicalData} {Δ : T.Segment.{max uF uV, uF}} {m : ℕ}
    (h : Δ.degree = m)
    (δ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier))
    (hγ : T.IsSegmentHead Δ (h.symm ▸ δ))
    (hunit : letI := T.topology; IsUnitarizable δ.representation) : HasCenter Δ 0 := by
  let := T.topology
  subst h
  exact hasCenter_of_isSegmentHead Δ δ hγ
    ⟨0, by simpa only [neg_zero, realPowerTwist_zero] using hunit.some⟩

set_option maxHeartbeats 1000000 in
/-- A representation isomorphic to the image of the longest normalized operator at the
centered exponents `k/2 - j` is a Langlands head of the Speh multisegment of a segment of
center `0`. -/
theorem exists_spehHead_of_normalizedValue
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (hn : 0 < n)
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    (k : ℕ)
    {J : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * n) F.Carrier)}
    (hJ : ∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (k + 1) n hn)
        Fin.revPerm (fun _ => δ) (fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv J.representation)) :
    letI := F.canonicalTopologicalData.topology
    ∃ (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF})
      (γ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier)),
      F.canonicalTopologicalData.IsSegmentHead Δ γ ∧ HasCenter Δ 0 ∧
      (spehSegmentMultisegment Δ (k + 1)).IsLanglandsHead J := by
  let T := F.canonicalTopologicalData
  let := T.topology
  obtain ⟨A, hA, ⟨e⟩⟩ := hJ
  obtain ⟨hirr, hunit, hsq⟩ := hδ
  let d : SpehDatum.{uF, uV} F T := ⟨n, hn, k + 1, k.succ_pos, δ⟩
  obtain ⟨Δ, hΔ, hγ⟩ := d.exists_segmentHead ⟨hirr, hunit, hsq⟩
  let B := BlockShape.uniform (k + 1) n hn
  let s : Fin B.length → ℂ := fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)
  have hs : StrictAnti (fun j => (s j).re) := by
    intro i j hij
    change i.val < j.val at hij
    simp only [s, Complex.ofReal_re]
    exact sub_lt_sub_left (by exact_mod_cast hij) _
  obtain ⟨-, hhead⟩ := strictLanglandsQuotientImage.{uF, uV} p F ψ ν ((k + 1) * n) B (fun _ => δ)
    (fun _ => ⟨hirr, hsq.isAdmissible, hunit, hsq⟩) s hs
  have hI : (d.segmentProductDatum Δ hΔ).induced = induced T B (fun _ => δ) s := by
    rw [d.segmentProductDatum_induced Δ hΔ]
    refine (twistedProductInduced_eq_induced_real T B (fun _ => δ) d.exponent).trans ?_
    congr 1
    funext j
    simp only [s, SpehDatum.exponent, d]
    push_cast
    ring
  refine ⟨Δ, hΔ.symm ▸ d.delta, hγ, hasCenter_zero_of_cast hΔ d.delta hγ hunit,
    d.segmentProductDatum Δ hΔ, d.segmentProductDatum_multisegment Δ hΔ,
    d.segmentProductDatum_isPrecedenceOrdered Δ hΔ,
    d.segmentProductDatum_hasSegmentHeads Δ hΔ hγ, ?_⟩
  rw [hI]
  exact (hhead A hA).of_targetEquiv e

/-- A Langlands head of a multisegment is irreducible and admissible. -/
theorem isIrreducible_isAdmissible_of_isLanglandsHead {T : F.TopologicalData}
    {a : T.Multisegment.{max uF uV, uF}} {m : ℕ}
    {P : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    (h : a.IsLanglandsHead P) :
    letI := T.topology
    Representation.IsIrreducible P.representation ∧ P.IsAdmissible := by
  let := T.topology
  obtain ⟨d, -, -, -, hhead⟩ := h
  exact ⟨hhead.1,
    TwoFactorCommutativity.isAdmissible_of_isIrreducible F T _ P.isSmooth hhead.1⟩

set_option maxHeartbeats 1000000 in
/-- `prod_isIrreducible_of_reverseEquiv` with the reversed product written as a value of the
normalized product functor. -/
theorem prod_isIrreducible_of_functorReverseEquiv {T : F.TopologicalData}
    {Γ Γ' : T.Segment.{max uF uV, uF}}
    {γ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier)}
    {γ' : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ'.degree F.Carrier)}
    (hγ : T.IsSegmentHead Γ γ) (hγ' : T.IsSegmentHead Γ' γ')
    {c c' : ℝ} (hc : HasCenter Γ c) (hc' : HasCenter Γ' c') (hcc : c' ≤ c)
    {k k' : ℕ} (hk : 0 < k) (hk' : 0 < k') {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    {S : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₁ F.Carrier)}
    {S' : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₂ F.Carrier)}
    (hS : (spehSegmentMultisegment Γ k).IsLanglandsHead S)
    (hS' : (spehSegmentMultisegment Γ' k').IsLanglandsHead S')
    (e : letI := T.topology
      ((T.normalizedProductInductionFunctor (Shahidi.twoBlocks n₁ n₂ h₁ h₂).reverse).obj
        (fun i => Parabolic.pairSmoothFamily T S S' i.rev)).representation.Equiv
        (SpehPair.prod T h₁ h₂ S S').representation) :
    letI := T.topology
    Representation.IsIrreducible (SpehPair.prod T h₁ h₂ S S').representation := by
  rw [normalizedProductInductionFunctor_obj T (Shahidi.twoBlocks n₁ n₂ h₁ h₂).reverse
    (fun i => Parabolic.pairSmoothFamily T S S' i.rev)] at e
  exact SpehPair.prod_isIrreducible_of_reverseEquiv hγ hγ' hc hc' hcc hk hk' h₁ h₂ hS hS' e

set_option maxHeartbeats 2000000 in
/-- Let `J₀`, `J₁` be Langlands heads of Speh multisegments of segments of center `0`. If
`N(σ, J, ·)` is holomorphic at `s` and `N(σ, σJ, ·)` is holomorphic at `σs`, for the
transposition `σ`, then `I(J, s) = J₀[s₀] × J₁[s₁]` is irreducible. -/
theorem induced_isIrreducible_of_spehHeads
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData (Shahidi.twoBlocks a b ha hb))
    (s : Fin 2 → ℂ)
    {Δ Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF}}
    {γ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier)}
    {γ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ'.degree F.Carrier)}
    (hγ : F.canonicalTopologicalData.IsSegmentHead Δ γ)
    (hγ' : F.canonicalTopologicalData.IsSegmentHead Δ' γ')
    (hc : HasCenter Δ 0) (hc' : HasCenter Δ' 0) {k k' : ℕ} (hk : 0 < k) (hk' : 0 < k')
    (hS : (spehSegmentMultisegment Δ k).IsLanglandsHead (J 0))
    (hS' : (spehSegmentMultisegment Δ' k').IsLanglandsHead (J 1))
    (σ : Equiv.Perm (Fin (Shahidi.twoBlocks a b ha hb).length)) (hσ : σ = Equiv.swap 0 1)
    (h₀ : IsNormalizedHolomorphicAt F ψ ν σ J s)
    (h₁ : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape (Shahidi.twoBlocks a b ha hb) σ)
      σ (permutedBlocks σ J) (permutedParameter σ s)) :
    letI := F.canonicalTopologicalData.topology
    Representation.IsIrreducible
      (induced F.canonicalTopologicalData (Shahidi.twoBlocks a b ha hb) J s).representation := by
  let T := F.canonicalTopologicalData
  let := T.topology
  subst hσ
  have hπ : ∀ i, Representation.IsIrreducible (J i).representation ∧ (J i).IsAdmissible := by
    intro i
    fin_cases i
    · exact isIrreducible_isAdmissible_of_isLanglandsHead hS
    · exact isIrreducible_isAdmissible_of_isLanglandsHead hS'
  have h₁' : IsNormalizedHolomorphicAt F ψ ν
      (B := permutedShape (Shahidi.twoBlocks a b ha hb) (Equiv.swap 0 1))
      (Equiv.swap 0 1 : Equiv.Perm (Fin (Shahidi.twoBlocks a b ha hb).length))⁻¹
      (permutedBlocks (Equiv.swap 0 1) J)
      (permutedParameter (Equiv.swap 0 1) s) := by
    exact h₁
  obtain ⟨e₁⟩ := nonempty_inducedEquiv_of_holomorphic ψ ν hcoc J hπ _ s h₀ h₁'
  obtain ⟨Δ₀, γ₀, hγ₀, hc₀, hS₀⟩ := SpehPair.exists_complexTwist_spehHead (s 0) hγ hc hS
  obtain ⟨Δ₁, γ₁, hγ₁, hc₁, hS₁⟩ := SpehPair.exists_complexTwist_spehHead (s 1) hγ' hc' hS'
  have hX : induced T (Shahidi.twoBlocks a b ha hb) J s =
      SpehPair.prod T ha hb (twistedBlocks T _ J s 0) (twistedBlocks T _ J s 1) := by
    unfold induced SpehPair.prod
    congr 1
    funext i
    fin_cases i <;> rfl
  rcases le_or_gt (s 1).re (s 0).re with hle | hlt
  · have hY := functor_obj_heq T rfl
      (B := permutedShape (Shahidi.twoBlocks a b ha hb) (Equiv.swap 0 1))
      (B' := (Shahidi.twoBlocks a b ha hb).reverse) rfl (fun i => by fin_cases i <;> rfl)
      (twistedBlocks T _ (permutedBlocks (Equiv.swap 0 1) J)
        (permutedParameter (Equiv.swap 0 1) s))
      (fun i => Parabolic.pairSmoothFamily T (twistedBlocks T _ J s 0)
        (twistedBlocks T _ J s 1) i.rev)
      (fun i => by fin_cases i <;> exact HEq.rfl)
    obtain ⟨e⟩ := nonempty_equiv_of_heq T rfl (heq_of_eq hX) hY e₁
    rw [hX]
    exact prod_isIrreducible_of_functorReverseEquiv hγ₀ hγ₁ hc₀ hc₁ (by linarith) hk hk' ha hb
      (S := twistedBlocks T _ J s 0) (S' := twistedBlocks T _ J s 1) hS₀ hS₁ e.symm
  · have hba : b + a = a + b := Nat.add_comm b a
    have hC : HEq ((T.normalizedProductInductionFunctor (Shahidi.twoBlocks b a hb ha).reverse).obj
        (fun i => Parabolic.pairSmoothFamily T (twistedBlocks T _ J s 1)
          (twistedBlocks T _ J s 0) i.rev))
        (induced T (Shahidi.twoBlocks a b ha hb) J s) :=
      functor_obj_heq T hba rfl (fun i => by fin_cases i <;> rfl) _ (twistedBlocks T _ J s)
        (fun i => by fin_cases i <;> exact HEq.rfl)
    have hC' : HEq (SpehPair.prod T hb ha (twistedBlocks T _ J s 1) (twistedBlocks T _ J s 0))
        (induced T _ (permutedBlocks (Equiv.swap 0 1) J)
          (permutedParameter (Equiv.swap 0 1) s)) :=
      functor_obj_heq T hba rfl (fun i => by fin_cases i <;> rfl) _ _
        (fun i => by fin_cases i <;> exact HEq.rfl)
    obtain ⟨e⟩ := nonempty_equiv_of_heq T hba.symm hC.symm hC'.symm e₁
    have hirr := prod_isIrreducible_of_functorReverseEquiv hγ₁ hγ₀ hc₁ hc₀ (by linarith)
      hk' hk hb ha (S := twistedBlocks T _ J s 1) (S' := twistedBlocks T _ J s 0) hS₁ hS₀ e
    exact (Weil.IsomorphismInvariance.irreducible_iff e₁).mpr (isIrreducible_of_heq T hba hC' hirr)

set_option maxHeartbeats 1000000 in
/-- MW §I.5, Lemma (ii), the implication "⇐", over a `p`-adic field. -/
theorem spehPairIrreducibilityCriterion :
    SpehPairIrreducibilityCriterionStatement.{uF, uV} := by
  intro p _ F ψ ν n n' hn hn' δ δ' hδ hδ' k k' J hJ0 hJ1 s S σ h₀ h₁
  obtain ⟨Δ, γ, hγ, hc, hS⟩ := exists_spehHead_of_normalizedValue ψ ν hn hδ k hJ0
  obtain ⟨Δ', γ', hγ', hc', hS'⟩ := exists_spehHead_of_normalizedValue ψ ν hn' hδ' k' hJ1
  exact induced_isIrreducible_of_spehHeads ψ ν normalizedCocycle _ _ J s hγ hγ' hc hc' k.succ_pos
    k'.succ_pos hS hS' σ rfl h₀ h₁

end Langlands.NormalizedIntertwining.SpehPairAssembly
