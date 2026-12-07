import Langlands.Covering.KazhdanPatterson.KPSegmentCommutation
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadSupport
import Langlands.Covering.KazhdanPatterson.KPTripleSupportMatrix
import Langlands.Covering.KazhdanPatterson.KPProductTripleExchange

/-! # Peeling the first member of a segment through a three-block multiplicity condition

Let `Δ₁ = [a, b]_ρ` with `a < b` and let `Δ₂` be a cuspidal segment whose first member is not
weakly equivalent to `ρν_ρ^a` or to any member of `[a + 1, b]_ρ`. If `Z([a, a]_ρ)` and
`Z([a + 1, b]_ρ)` each commute irreducibly with `Z(Δ₂)`, then the products of `Z(Δ₁)` and
`Z(Δ₂)` in either order at the same central character are irreducible and isomorphic
(`KPProductCalculus.segmentPeelStepTriple`). This serves the induction of Lapid and Mínguez,
Appendix A, Lemma A.7, by a route of its own. In the final case of that proof Lemma A.8 is applied
to the two factors `ρν_ρ^a` and `Z([a + 1, b]_ρ) × Z(Δ₂)`; here multiplicity one is checked at the
three-block shape instead, which needs the additional hypothesis that the first member of `Δ₂` is
not weakly equivalent to a member of `[a + 1, b]_ρ`. The step covers configurations where the
two-block step `KPProductCalculus.segmentPeelStep` does not apply: a member of `Δ₂` other than the
first may be weakly equivalent to `ρν_ρ^a`.

The multiplicity input is
`KPJacquetInductionSupportCriterionFor.segmentTripleMultiplicityOne`. It combines the diagonal
support matrices of module `KPTripleSupportMatrix` with the facts about the segment
representations proved here: `Z([a, a]_ρ)` has the single weak cuspidal support `{[ρν_ρ^a]}`,
`Z([a + 1, b]_ρ)` has one weak cuspidal support, made of the classes of its members, and the
class of the first member of `Δ₂` lies in every head of `Z(Δ₂)`
(`IsKPSegmentSocle.kpJacquetHeadContains`, from `KPSegmentHeadSupportFor`). -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
/-- Genuine smooth representations of the cover of `GL_s(F)`. -/
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

omit [NeZero n] in
/-- For a cuspidal segment `Δ`, the weak class of the first member of `Δ` lies in every head of
`Z(Δ)_ω` (`KPSegmentHeadSupportFor` and `IsKPSegmentSocle.member_zero_mem`). -/
theorem IsKPSegmentSocle.kpJacquetHeadContains
    (hhead : KPSegmentHeadSupportFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε) (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ} {Z : 𝓡 Δ.val.degree}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z) :
    KPJacquetHeadContains hn hA K H c D ε Z
      (kpWeakClassOf hn K H c D ε (Δ.val.member 0)
        (KPSegment.member_isIrreducible Δ.val 0 Δ.property.1.1)) :=
  ⟨fun _ hS => IsKPSegmentSocle.member_zero_mem hfac Δ hZ hS,
    fun b t hb ht h σ hsq σ₁ σ₂ h₁ h₂ m ω' hten S hS =>
      hhead Δ ω Z hZ b t hb ht h σ σ₁ σ₂ m ω' h₁ h₂ hsq hten S hS⟩


omit [NeZero n] in
/-- A representation `Z(Δ)_ω` has one weak cuspidal support, and each of its classes is the weak
class of a member of `Δ`. -/
theorem IsKPSegmentSocle.exists_unique_support (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ} {Z : 𝓡 Δ.val.degree}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z) :
    ∃ S : Multiset (KPWeakClass hn K H c D ε),
      (∀ T, IsKPWeakCuspidalSupport hn hA K H c D ε Z T → T = S) ∧
        ∀ w ∈ S, ∃ l : Fin Δ.val.shape.length, Δ.memberWeakClass l = w := by
  refine ⟨_, fun T hT => IsKPSegmentSocle.isKPWeakCuspidalSupport_eq hfac Δ hZ hT, fun w hw => ?_⟩
  obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hw
  exact ⟨k, rfl⟩

omit [NeZero n] in
/-- Every weak cuspidal support of `Z([a, a]_ρ)_ω`, for the one-member initial subsegment of
`[a, b]_ρ`, is the single weak class of `ρν_ρ^a`. -/
theorem IsKPSegmentSocle.isKPWeakCuspidalSupport_initial_one
    (hfac : KPTensorFactorsFor hn hA K H c D ε) (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (𝒢 (Δ.val.initial 1 Nat.one_pos).degree).Extension →* ℂˣ}
    {Z : 𝓡 (Δ.val.initial 1 Nat.one_pos).degree}
    (hZ : IsKPSegmentSocle hn hA K H c D ε (Δ.val.initial 1 Nat.one_pos) ω Z)
    {T : Multiset (KPWeakClass hn K H c D ε)}
    (hT : IsKPWeakCuspidalSupport hn hA K H c D ε Z T) : T = {Δ.memberWeakClass 0} := by
  rw [← Multiset.replicate_one, Multiset.eq_replicate]
  refine ⟨?_, IsKPSegmentSocle.initial_one_concentrated hfac Δ hZ T hT⟩
  rw [IsKPSegmentSocle.isKPWeakCuspidalSupport_eq hfac (Δ.initial 1 Nat.one_pos) hZ hT,
    Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  rfl

/-- For `Δ = [a, b]_ρ` with `a < b` and a class `v` that is not the weak class of a member of
`[a + 1, b]_ρ`, the representation `Z([a + 1, b]_ρ)_ω` has one weak cuspidal support `S`, and
neither the weak class of `ρν_ρ^a` nor `v` lies in `S`. -/
theorem IsKPSegmentSocle.exists_support_terminal_one (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hlen : 1 < Δ.val.length)
    {v : KPWeakClass hn K H c D ε}
    (hnot : ∀ l : Fin (Δ.terminal 1 hlen).val.shape.length,
      (Δ.terminal 1 hlen).memberWeakClass l ≠ v)
    {ω : Subgroup.center (𝒢 (Δ.val.terminal 1 hlen).degree).Extension →* ℂˣ}
    {Z : 𝓡 (Δ.val.terminal 1 hlen).degree}
    (hZ : IsKPSegmentSocle hn hA K H c D ε (Δ.val.terminal 1 hlen) ω Z) :
    ∃ S : Multiset (KPWeakClass hn K H c D ε),
      (∀ T, IsKPWeakCuspidalSupport hn hA K H c D ε Z T → T = S) ∧
        Δ.memberWeakClass 0 ∉ S ∧ v ∉ S := by
  have hS := IsKPSegmentSocle.exists_unique_support hfac (Δ.terminal 1 hlen) hZ
  refine ⟨hS.choose, hS.choose_spec.1, fun hu => ?_, fun hv => ?_⟩
  · have hl := hS.choose_spec.2 _ hu
    exact Δ.terminal_memberWeakClass_ne_zero hlen Nat.one_pos _ hl.choose_spec
  · have hl := hS.choose_spec.2 _ hv
    exact hnot _ hl.choose_spec

/-- Under the support criterion, for `Δ₁ = [a, b]_ρ` with `a < b` and a cuspidal segment `Δ₂`
whose first member is not weakly equivalent to `ρν_ρ^a` or to any member of `[a + 1, b]_ρ`, every
metaplectic tensor product `(Z([a, a]_ρ) ⊗ Z([a + 1, b]_ρ) ⊗ Z(Δ₂))_ω` occurs with multiplicity
one in the Jacquet module of its normalized induction along the corresponding three-block
shape. -/
theorem KPJacquetInductionSupportCriterionFor.segmentTripleMultiplicityOne
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hhead : KPSegmentHeadSupportFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hlen : 1 < Δ₁.val.length)
    (hne : Δ₁.memberWeakClass 0 ≠ Δ₂.memberWeakClass 0)
    (hnot : ∀ l : Fin (Δ₁.terminal 1 hlen).val.shape.length,
      (Δ₁.terminal 1 hlen).memberWeakClass l ≠ Δ₂.memberWeakClass 0)
    {ωI : Subgroup.center (𝒢 (Δ₁.val.initial 1 Nat.one_pos).degree).Extension →* ℂˣ}
    {ωT : Subgroup.center (𝒢 (Δ₁.val.terminal 1 hlen).degree).Extension →* ℂˣ}
    {ω₂ : Subgroup.center (𝒢 Δ₂.val.degree).Extension →* ℂˣ}
    {ZI : 𝓡 (Δ₁.val.initial 1 Nat.one_pos).degree} {ZT : 𝓡 (Δ₁.val.terminal 1 hlen).degree}
    {Z₂ : 𝓡 Δ₂.val.degree}
    (hZI : IsKPSegmentSocle hn hA K H c D ε (Δ₁.val.initial 1 Nat.one_pos) ωI ZI)
    (hZT : IsKPSegmentSocle hn hA K H c D ε (Δ₁.val.terminal 1 hlen) ωT ZT)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂) {N : ℕ}
    (h : (Δ₁.val.initial 1 Nat.one_pos).degree + (Δ₁.val.terminal 1 hlen).degree +
      Δ₂.val.degree = N)
    (ω : Subgroup.center (𝒢 N).Extension →* ℂˣ) :
    IsKPProductJacquetMultiplicityOne hn hA K H c D ε
      (BlockShape.ofTriple _ _ _ (Δ₁.val.initial 1 Nat.one_pos).degree_pos
        (Δ₁.val.terminal 1 hlen).degree_pos Δ₂.val.degree_pos h) (by simp)
      (blockTripleFamily (T := fun s => 𝓡 s) (Δ₁.val.initial 1 Nat.one_pos).degree_pos
        (Δ₁.val.terminal 1 hlen).degree_pos Δ₂.val.degree_pos h ZI ZT Z₂) ω := by
  have hS := IsKPSegmentSocle.exists_support_terminal_one hfac Δ₁ hlen hnot hZT
  exact hcrit.tripleMultiplicityOne _ _ _ h hZI.isIrreducible hZT.isIrreducible
    hZ₂.isIrreducible hne hS.choose_spec.2.1 hS.choose_spec.2.2
    (fun _ hT => IsKPSegmentSocle.isKPWeakCuspidalSupport_initial_one hfac Δ₁ hZI hT)
    hS.choose_spec.1 (IsKPSegmentSocle.kpJacquetHeadContains hhead hfac Δ₂ hZ₂) ω

/-- The peeling step with a three-block multiplicity condition. Let `Δ₁ = [a, b]_ρ` with
`a < b` and `Δ₂` be cuspidal segments such that the first member of `Δ₂` is not weakly
equivalent to `ρν_ρ^a` or to any member of `[a + 1, b]_ρ`. Let `Z(Δ₁)`, `Z(Δ₂)`, `Z([a, a]_ρ)` and
`Z([a + 1, b]_ρ)` be segment representations (at any central characters). Let `W` be
irreducible and a product both of `(Z([a, a]_ρ), Z(Δ₂))` and of `(Z(Δ₂), Z([a, a]_ρ))`, and let
`X` be irreducible and a product both of `(Z([a + 1, b]_ρ), Z(Δ₂))` and of
`(Z(Δ₂), Z([a + 1, b]_ρ))`. Then products `P₁₂` of `(Z(Δ₁), Z(Δ₂))` and `P₂₁` of
`(Z(Δ₂), Z(Δ₁))` at the same character are irreducible and isomorphic. Unlike
`KPProductCalculus.segmentPeelStep`, members of `Δ₂` other than the first may be weakly
equivalent to `ρν_ρ^a`. -/
theorem KPProductCalculus.segmentPeelStepTriple (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (hhead : KPSegmentHeadSupportFor hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hlen : 1 < Δ₁.val.length)
    (hne : Δ₁.memberWeakClass 0 ≠ Δ₂.memberWeakClass 0)
    (hnot : ∀ l : Fin (Δ₁.terminal 1 hlen).val.shape.length,
      (Δ₁.terminal 1 hlen).memberWeakClass l ≠ Δ₂.memberWeakClass 0)
    {ω₁ : Subgroup.center ((K Δ₁.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ω₂ : Subgroup.center ((K Δ₂.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ωI : Subgroup.center ((K (Δ₁.val.initial 1 Nat.one_pos).degree).pointwiseMul
      (determinantTwist H c)).Extension →* ℂˣ}
    {ωT : Subgroup.center ((K (Δ₁.val.terminal 1 hlen).degree).pointwiseMul
      (determinantTwist H c)).Extension →* ℂˣ}
    {Z₁ : KPGenuineSmoothRep.{u, u} ((K Δ₁.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ₁.val.degree).topology ε}
    {Z₂ : KPGenuineSmoothRep.{u, u} ((K Δ₂.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ₂.val.degree).topology ε}
    {ZI : KPGenuineSmoothRep.{u, u}
      ((K (Δ₁.val.initial 1 Nat.one_pos).degree).pointwiseMul (determinantTwist H c))
      (D (Δ₁.val.initial 1 Nat.one_pos).degree).topology ε}
    {ZT : KPGenuineSmoothRep.{u, u}
      ((K (Δ₁.val.terminal 1 hlen).degree).pointwiseMul (determinantTwist H c))
      (D (Δ₁.val.terminal 1 hlen).degree).topology ε}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂)
    (hZI : IsKPSegmentSocle hn hA K H c D ε (Δ₁.val.initial 1 Nat.one_pos) ωI ZI)
    (hZT : IsKPSegmentSocle hn hA K H c D ε (Δ₁.val.terminal 1 hlen) ωT ZT)
    {s₂ s₃ N : ℕ}
    (h₂ : (Δ₁.val.initial 1 Nat.one_pos).degree + Δ₂.val.degree = s₂)
    (h₂' : Δ₂.val.degree + (Δ₁.val.initial 1 Nat.one_pos).degree = s₂)
    (h₃ : (Δ₁.val.terminal 1 hlen).degree + Δ₂.val.degree = s₃)
    (h₃' : Δ₂.val.degree + (Δ₁.val.terminal 1 hlen).degree = s₃)
    (hN : Δ₁.val.degree + Δ₂.val.degree = N) (hN' : Δ₂.val.degree + Δ₁.val.degree = N)
    {W : KPGenuineSmoothRep.{u, u} ((K s₂).pointwiseMul (determinantTwist H c))
      (D s₂).topology ε}
    {X : KPGenuineSmoothRep.{u, u} ((K s₃).pointwiseMul (determinantTwist H c))
      (D s₃).topology ε}
    (hW : letI := (D s₂).topology; W.obj.IsIrreducible)
    (hX : letI := (D s₃).topology; X.obj.IsIrreducible)
    {ωW : Subgroup.center ((K s₂).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hW₁ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ (Δ₁.val.initial 1 Nat.one_pos).degree_pos Δ₂.val.degree_pos h₂)
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        (Δ₁.val.initial 1 Nat.one_pos).degree_pos Δ₂.val.degree_pos h₂ ZI Z₂) ωW W)
    (hW₂ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₂.val.degree_pos (Δ₁.val.initial 1 Nat.one_pos).degree_pos h₂')
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        Δ₂.val.degree_pos (Δ₁.val.initial 1 Nat.one_pos).degree_pos h₂' Z₂ ZI) ωW W)
    {ωX : Subgroup.center ((K s₃).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hX₁ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ (Δ₁.val.terminal 1 hlen).degree_pos Δ₂.val.degree_pos h₃)
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        (Δ₁.val.terminal 1 hlen).degree_pos Δ₂.val.degree_pos h₃ ZT Z₂) ωX X)
    (hX₂ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₂.val.degree_pos (Δ₁.val.terminal 1 hlen).degree_pos h₃')
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        Δ₂.val.degree_pos (Δ₁.val.terminal 1 hlen).degree_pos h₃' Z₂ ZT) ωX X)
    {ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {P₁₂ P₂₁ : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε}
    (hP₁₂ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos hN) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        Δ₁.val.degree_pos Δ₂.val.degree_pos hN Z₁ Z₂) ω P₁₂)
    (hP₂₁ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₂.val.degree_pos Δ₁.val.degree_pos hN') Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        Δ₂.val.degree_pos Δ₁.val.degree_pos hN' Z₂ Z₁) ω P₂₁) :
    (letI := (D N).topology; P₁₂.obj.IsIrreducible) ∧
      (letI := (D N).topology; P₂₁.obj.IsIrreducible) ∧ Nonempty (P₁₂ ≅ P₂₁) := by
  have h₁ : (Δ₁.val.initial 1 Nat.one_pos).degree + (Δ₁.val.terminal 1 hlen).degree =
      Δ₁.val.degree := Δ₁.val.initial_degree_add_terminal_degree 1 Nat.one_pos hlen
  have hI := hcalc.exists_initialSplit_product Δ₁.val Δ₁.property.1.1 Δ₁.property.1.2 1
    Nat.one_pos hlen hZ₁ hZI hZT
  have hI' := hcalc.exists_terminalSplit_product_of_socle hrev Δ₁.val Δ₁.property.1.1
    Δ₁.property.1.2 Δ₁.property.2 1 Nat.one_pos hlen hZ₁ hZI hZT
  have hmult := hcrit.segmentTripleMultiplicityOne hhead hfac Δ₁ Δ₂ hlen hne hnot hZI hZT hZ₂
    (by omega) ω
  exact hcalc.exchangeTriple (Δ₁.val.initial 1 Nat.one_pos).degree_pos
    (Δ₁.val.terminal 1 hlen).degree_pos Δ₂.val.degree_pos h₁ ((Nat.add_comm _ _).trans h₁)
    h₂ h₂' h₃ h₃' hN hN' hZI.isIrreducible hZT.isIrreducible hZ₂.isIrreducible
    hZ₁.isIrreducible hW hX hI.choose_spec.1 hI'.choose_spec.1 hI.choose_spec.2
    hI'.choose_spec.2 hW₁ hW₂ hX₁ hX₂ hP₁₂ hP₂₁ hmult

/-- The three-block peeling step for `KPSegmentsCommute`: let `Δ₁ = [a, b]_ρ` with `a < b`, let the
first member of `Δ₂` be weakly equivalent neither to `ρν_ρ^a` nor to any member of
`[a + 1, b]_ρ`, and let `[a, a]_ρ` and `[a + 1, b]_ρ` commute with `Δ₂`. Then `Δ₁` commutes with
`Δ₂`. -/
theorem KPProductCalculus.segmentsCommute_of_peelTriple (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (hhead : KPSegmentHeadSupportFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hlen : 1 < Δ₁.val.length)
    (hne : Δ₁.memberWeakClass 0 ≠ Δ₂.memberWeakClass 0)
    (hnot : ∀ l : Fin (Δ₁.terminal 1 hlen).val.shape.length,
      (Δ₁.terminal 1 hlen).memberWeakClass l ≠ Δ₂.memberWeakClass 0)
    (hI : KPSegmentsCommute hn hA K H c D ε (Δ₁.initial 1 Nat.one_pos) Δ₂)
    (hT : KPSegmentsCommute hn hA K H c D ε (Δ₁.terminal 1 hlen) Δ₂) :
    KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ := by
  intro ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ N hN hN' ω P₁₂ P₂₁ hP₁₂ hP₂₁
  obtain ⟨ωI, ZI, hZI⟩ := hex (Δ₁.initial 1 Nat.one_pos)
  obtain ⟨ωT, ZT, hZT⟩ := hex (Δ₁.terminal 1 hlen)
  obtain ⟨ωW, W, hW, hW₁, hW₂⟩ :=
    hcalc.exists_isKPCommutingProduct hI hZI hZ₂ rfl (Nat.add_comm _ _)
  obtain ⟨ωX, X, hX, hX₁, hX₂⟩ :=
    hcalc.exists_isKPCommutingProduct hT hZT hZ₂ rfl (Nat.add_comm _ _)
  exact hcalc.segmentPeelStepTriple hcrit hfac hrev hhead Δ₁ Δ₂ hlen hne hnot hZ₁ hZ₂ hZI hZT
    _ _ _ _ hN hN' hW hX hW₁ hW₂ hX₁ hX₂ hP₁₂ hP₂₁

end Langlands.KazhdanPatterson
