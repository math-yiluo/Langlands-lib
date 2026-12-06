import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalPairSupport
import Langlands.Covering.KazhdanPatterson.KPProductWeakSupport
import Langlands.Covering.KazhdanPatterson.KPWeakClassScalarValues

/-! # Avoiding the weak class of the beginning of a segment

The weak class `[b(Δ)]` of the first member of a cuspidal segment `Δ` is not the weak class of
any member of a terminal subsegment `[a + q, b]_ρ` with `q > 0`. If every weak cuspidal support
of `X` consists of weak classes of members of two cuspidal segments, none of which is
`[b(Δ)]`, then `X` avoids `[b(Δ)]`. Under the support criterion, avoidance gives the Jacquet
multiplicity-one property of the pair `(ρ, X)`, both for `ρ = b(Δ)` and for `ρ` whose weak
cuspidal supports are concentrated on the avoided class, such as `Z([a, a]_ρ)_ω`: every class of
every weak cuspidal support of `Z(Δ)_ω` is the weak class of a member of `Δ`.

Mirrored lemmas treat the end: the weak class of `ρν_ρ^{a+q}`, the first member of `[a + q, b]_ρ`,
is not the weak class of any member of `[a, a + q - 1]_ρ`; for the pair `(X, ρ)` with `ρ` on the
right, concentrated weak cuspidal supports again give multiplicity one, and `Z([b, b]_ρ)_ω` has
them concentrated on the class of `ρν_ρ^b`. -/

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

/-- The terminal subsegment `[a + q, b]_ρ` of a cuspidal segment `[a, b]_ρ`, for
`q < b - a + 1`. -/
def KPCuspidalSegment.terminal (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (q : ℕ)
    (hq : q < Δ.val.length) : KPCuspidalSegment.{u, u} hn hA K H c D ε :=
  ⟨Δ.val.terminal q hq, Δ.property⟩

/-- For `0 < q`, the cuspidal segment `[a, a + q - 1]_ρ` with the base and start of a cuspidal
segment `[a, b]_ρ`. It is an initial subsegment of `[a, b]_ρ` when `q ≤ b - a + 1`; for larger
`q` it extends `[a, b]_ρ` beyond `b`. -/
def KPCuspidalSegment.initial (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (q : ℕ)
    (hq : 0 < q) : KPCuspidalSegment.{u, u} hn hA K H c D ε :=
  ⟨Δ.val.initial q hq, Δ.property⟩

/-- Members of cuspidal segments with the same base class, rank and reducibility exponent at
different positions of the cuspidal line have different weak classes. -/
theorem KPCuspidalSegment.memberWeakClass_ne_of_start_add_ne
    {Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε} (hb : Δ.baseClass = Δ'.baseClass)
    (hr : Δ.val.rank = Δ'.val.rank) (he : Δ.val.exponent = Δ'.val.exponent) {i j : ℕ}
    (hne : Δ.val.start + (i : ℤ) ≠ Δ'.val.start + (j : ℤ)) :
    Δ.memberWeakClass i ≠ Δ'.memberWeakClass j :=
  fun h => hne (KPCuspidalSegment.start_add_eq_of_memberWeakClass_eq hb hr he h)

/-- For `q > 0`, no member of the terminal subsegment `[a + q, b]_ρ` has the weak class of the
first member `ρν_ρ^a` of `[a, b]_ρ`. -/
theorem KPCuspidalSegment.terminal_memberWeakClass_ne_zero
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) {q : ℕ} (hq : q < Δ.val.length)
    (hq0 : 0 < q) (j : ℕ) :
    (Δ.terminal q hq).memberWeakClass j ≠ Δ.memberWeakClass 0 := by
  have hb : (Δ.terminal q hq).baseClass = Δ.baseClass := by
    unfold KPCuspidalSegment.baseClass KPCuspidalSegment.terminal
    rfl
  have hs : (Δ.terminal q hq).val.start = Δ.val.start + (q : ℤ) := rfl
  refine KPCuspidalSegment.memberWeakClass_ne_of_start_add_ne (Δ := Δ.terminal q hq) (Δ' := Δ)
    (i := j) (j := 0) hb rfl rfl ?_
  rw [hs]
  omega

omit [NeZero n] in
/-- If every weak cuspidal support of `X` consists of weak classes of members of `Δ₁` and of
`Δ₂`, and no member of `Δ₁` or `Δ₂` (offsets below the length) has the weak class `x`, then `X`
avoids `x`. -/
theorem KPWeakSupportInSegmentMembers.kpAvoidsWeakClass
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {N : ℕ}
    {X : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε}
    (hX : KPWeakSupportInSegmentMembers Δ₁ Δ₂ X) {x : KPWeakClass hn K H c D ε}
    (h₁ : ∀ l : Fin Δ₁.val.shape.length, Δ₁.memberWeakClass l ≠ x)
    (h₂ : ∀ l : Fin Δ₂.val.shape.length, Δ₂.memberWeakClass l ≠ x) :
    KPAvoidsWeakClass hn hA K H c D ε X x := by
  intro T hT hx
  rcases hX T hT x hx with ⟨l, hl⟩ | ⟨l, hl⟩
  · exact h₁ l hl
  · exact h₂ l hl

/-- If every weak cuspidal support of `X` consists of weak classes of members of a terminal
subsegment `[a + q, b]_ρ` (`q > 0`) of `Δ₁ = [a, b]_ρ` and of members of `Δ₂`, and no member of
`Δ₂` has the weak class of `ρν_ρ^a`, then `X` avoids the weak class of `ρν_ρ^a`. -/
theorem KPWeakSupportInSegmentMembers.kpAvoidsWeakClass_terminal
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {q : ℕ} (hq : q < Δ₁.val.length)
    (hq0 : 0 < q) {N : ℕ}
    {X : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε}
    (hX : KPWeakSupportInSegmentMembers (Δ₁.terminal q hq) Δ₂ X)
    (h₂ : ∀ l : Fin Δ₂.val.shape.length, Δ₂.memberWeakClass l ≠ Δ₁.memberWeakClass 0) :
    KPAvoidsWeakClass hn hA K H c D ε X (Δ₁.memberWeakClass 0) :=
  hX.kpAvoidsWeakClass (fun l => Δ₁.terminal_memberWeakClass_ne_zero hq hq0 l) h₂

/-- Under the support criterion, if `X` avoids the weak class of an irreducible quasicuspidal
`ρ`, the pair `(ρ, X)` satisfies the Jacquet multiplicity-one condition
`IsKPProductJacquetMultiplicityOne` for every central character `ω`. -/
theorem KPJacquetInductionSupportCriterionFor.isKPProductJacquetMultiplicityOne_of_avoids
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε) {d t N : ℕ} (hd : 0 < d) (ht : 0 < t)
    (h : d + t = N)
    {ρ : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    (hρ : letI := (D d).topology; ρ.obj.IsIrreducible)
    (hcusp : letI := (D d).topology
      IsKPQuasicuspidal ((K d).pointwiseMul (determinantTwist H c)) (D d) hn
        ρ.obj.representation)
    {X : KPGenuineSmoothRep.{u, u} ((K t).pointwiseMul (determinantTwist H c)) (D t).topology ε}
    (hXirr : letI := (D t).topology; X.obj.IsIrreducible)
    (hX : KPAvoidsWeakClass hn hA K H c D ε X (kpWeakClassOf hn K H c D ε ρ hρ))
    (ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ) :
    IsKPProductJacquetMultiplicityOne hn hA K H c D ε (BlockShape.ofPair d t hd ht h)
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) hd ht h ρ X) ω := by
  intro m τ hτ
  obtain ⟨ωρ, hωρ⟩ := exists_centralCharacter_of_irreducible_localCover _ (D d) ρ.obj hρ
  exact (hcrit.multiplicityOne_quasicuspidal_pair hfac hd ht h hρ hcusp ωρ hωρ hXirr hX m ω τ
    hτ).1

/-- Under the support criterion, if `X` avoids the weak class of the first member `ρν_ρ^a` of a
cuspidal segment `[a, b]_ρ`, the pair `(ρν_ρ^a, X)` satisfies the Jacquet multiplicity-one
condition `IsKPProductJacquetMultiplicityOne` for every central character `ω`. -/
theorem KPJacquetInductionSupportCriterionFor.isKPProductJacquetMultiplicityOne_segmentStart
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε) (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {t N : ℕ} (ht : 0 < t) (h : Δ.val.rank + t = N)
    {X : KPGenuineSmoothRep.{u, u} ((K t).pointwiseMul (determinantTwist H c)) (D t).topology ε}
    (hXirr : letI := (D t).topology; X.obj.IsIrreducible)
    (hX : KPAvoidsWeakClass hn hA K H c D ε X (Δ.memberWeakClass 0))
    (ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ) :
    IsKPProductJacquetMultiplicityOne hn hA K H c D ε
      (BlockShape.ofPair Δ.val.rank t Δ.val.rank_pos ht h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) Δ.val.rank_pos ht h
        (Δ.val.member 0) X) ω :=
  hcrit.isKPProductJacquetMultiplicityOne_of_avoids hfac Δ.val.rank_pos ht h
    (KPSegment.member_isIrreducible Δ.val 0 Δ.property.1.1)
    (KPSegment.member_quasicuspidal hn Δ.val Δ.property.1.2 0) hXirr hX ω

omit [NeZero n] in
/-- If every class of every weak cuspidal support of `ρ` is `x` and `X` avoids `x`, the pair
`(ρ, X)` has disjoint weak cuspidal supports. -/
theorem kpWeakCuspidalSupportsDisjoint_pair_of_concentrated {d t N : ℕ} (hd : 0 < d)
    (ht : 0 < t) (h : d + t = N)
    {ρ : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    {x : KPWeakClass hn K H c D ε}
    (hρx : ∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε ρ S → ∀ y ∈ S, y = x)
    {X : KPGenuineSmoothRep.{u, u} ((K t).pointwiseMul (determinantTwist H c)) (D t).topology ε}
    (hX : KPAvoidsWeakClass hn hA K H c D ε X x) :
    KPWeakCuspidalSupportsDisjoint (hn := hn) (hA := hA) (BlockShape.ofPair d t hd ht h)
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) hd ht h ρ X) := by
  intro i j hij S T hS hT y hyS hyT
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact hX T hT (hρx S hS y hyS ▸ hyT)
  · exact hX S hS (hρx T hT y hyT ▸ hyS)
  · exact hij rfl

omit [NeZero n] in
/-- Under the support criterion, if every class of every weak cuspidal support of the
irreducible `ρ` is `x` and the irreducible `X` avoids `x`, the pair `(ρ, X)` satisfies the
Jacquet multiplicity-one condition `IsKPProductJacquetMultiplicityOne`. -/
theorem KPJacquetInductionSupportCriterionFor.isKPProductJacquetMultiplicityOne_of_concentrated
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε) {d t N : ℕ} (hd : 0 < d)
    (ht : 0 < t) (h : d + t = N)
    {ρ : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    (hρ : letI := (D d).topology; ρ.obj.IsIrreducible) {x : KPWeakClass hn K H c D ε}
    (hρx : ∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε ρ S → ∀ y ∈ S, y = x)
    {X : KPGenuineSmoothRep.{u, u} ((K t).pointwiseMul (determinantTwist H c)) (D t).topology ε}
    (hXirr : letI := (D t).topology; X.obj.IsIrreducible)
    (hX : KPAvoidsWeakClass hn hA K H c D ε X x)
    (ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ) :
    IsKPProductJacquetMultiplicityOne hn hA K H c D ε (BlockShape.ofPair d t hd ht h)
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) hd ht h ρ X) ω := by
  intro m τ hτ
  have hπ : ∀ i, letI := (D ((BlockShape.ofPair d t hd ht h).size i)).topology
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) hd ht h ρ X
          i).obj.IsIrreducible := by
    intro i
    fin_cases i
    exacts [hρ, hXirr]
  exact (hcrit.multiplicityOne_of_disjoint Nat.zero_lt_two hπ
    (kpWeakCuspidalSupportsDisjoint_pair_of_concentrated hd ht h hρx hX) m ω τ hτ).1

omit [NeZero n] in
/-- Let `Z` be the irreducible socle of the normalized induction of a metaplectic tensor product
`τ` of irreducible quasicuspidal representations `ρs i` of covers of the same `GL_d(F)`. Every
class of every weak cuspidal support of `Z` is the weak class of some `ρs i`. -/
theorem mem_isKPWeakCuspidalSupport_of_isIrreducibleSocle
    (hfac : KPTensorFactorsFor hn hA K H c D ε) {r d : ℕ} (hd : 0 < d) {B : BlockShape r}
    (hB : 0 < B.length) (hBd : ∀ i, B.size i = d)
    {ρs : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε}
    (hρs : ∀ i, letI := (D (B.size i)).topology; (ρs i).obj.IsIrreducible)
    (hρc : ∀ i, letI := (D (B.size i)).topology
      IsKPQuasicuspidal ((K (B.size i)).pointwiseMul (determinantTwist H c)) (D (B.size i)) hn
        (ρs i).obj.representation)
    {m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      (B.leviEmbedding F)}
    {ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {τ : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε B}
    (hτ : IsGenuineMetaplecticTensorProduct B n ((K r).pointwiseMul (determinantTwist H c)) hn
      (D r) ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB ρs ω τ)
    {Z : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε}
    (hsoc : letI := (D r).topology
      Classification.IsIrreducibleSocle ((kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c))
        (D r) hn ε B).obj τ).obj.representation Z.obj.representation)
    {T : Multiset (KPWeakClass hn K H c D ε)}
    (hT : IsKPWeakCuspidalSupport hn hA K H c D ε Z T) {x : KPWeakClass hn K H c D ε}
    (hx : x ∈ T) : ∃ l, kpWeakClassOf hn K H c D ε (ρs l) (hρs l) = x := by
  have hcusp := isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct _ (D r) hn ε B hB _
    H c m hA _ _ hρc ω τ hτ
  have hsub : letI := (D r).topology; Z.obj.IsSubrepresentation
      ((kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε B).obj
        τ).obj := by
    let := (D r).topology
    exact SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hsoc
  rw [IsKPWeakCuspidalSupport.eq_of_size_eq hn hA K H c D ε hfac hd B hB hBd Z hsoc.1 m ω ρs
    hρs τ hτ hcusp hsub hT] at hx
  obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hx
  exact ⟨k, rfl⟩

omit [NeZero n] in
/-- Every class of every weak cuspidal support of a representation `Z(Δ)_ω` is the weak class of
a member of `Δ`. -/
theorem IsKPSegmentSocle.mem_isKPWeakCuspidalSupport (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center ((K Δ.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} ((K Δ.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ.val.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z) {T : Multiset (KPWeakClass hn K H c D ε)}
    (hT : IsKPWeakCuspidalSupport hn hA K H c D ε Z T) {x : KPWeakClass hn K H c D ε}
    (hx : x ∈ T) : ∃ l : Fin Δ.val.shape.length, Δ.memberWeakClass l = x := by
  exact mem_isKPWeakCuspidalSupport_of_isIrreducibleSocle hfac (r := Δ.val.degree)
    (d := Δ.val.rank) (B := Δ.val.shape) (ρs := Δ.val.factors) (m := hZ.choose) (ω := ω)
    (τ := hZ.choose_spec.choose) (Z := Z) Δ.val.rank_pos Δ.val.length_pos (fun _ => rfl)
    (fun l => KPSegment.member_isIrreducible Δ.val l Δ.property.1.1)
    (KPCuspidalSegment.factors_quasicuspidal Δ) hZ.choose_spec.choose_spec.1
    hZ.choose_spec.choose_spec.2 hT hx

omit [NeZero n] in
/-- Every class of every weak cuspidal support of a representation `Z([a, a]_ρ)_ω` of the
one-member initial subsegment of `[a, b]_ρ` is the weak class of `ρν_ρ^a`. -/
theorem IsKPSegmentSocle.initial_one_concentrated (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center ((K (Δ.val.initial 1 Nat.one_pos).degree).pointwiseMul
      (determinantTwist H c)).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u}
      ((K (Δ.val.initial 1 Nat.one_pos).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.val.initial 1 Nat.one_pos).degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε (Δ.val.initial 1 Nat.one_pos) ω Z) :
    ∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε Z S → ∀ y ∈ S, y = Δ.memberWeakClass 0 := by
  intro S hS y hy
  obtain ⟨l, rfl⟩ := IsKPSegmentSocle.mem_isKPWeakCuspidalSupport hfac
    (Δ.initial 1 Nat.one_pos) hZ hS hy
  have hl : (l : ℕ) = 0 := Nat.lt_one_iff.mp l.isLt
  change (Δ.initial 1 Nat.one_pos).memberWeakClass (l : ℕ) = Δ.memberWeakClass 0
  rw [hl]
  rfl


/-- For `j < q`, the twist at offset `j` of the initial subsegment `[a, a + q - 1]_ρ` of
`[a, b]_ρ` does not have the weak class of the first member `ρν_ρ^{a+q}` of the terminal subsegment
`[a + q, b]_ρ`. -/
theorem KPCuspidalSegment.initial_memberWeakClass_ne_terminal_zero
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) {q : ℕ} (hq : 0 < q)
    (hqm : q < Δ.val.length) {j : ℕ} (hj : j < q) :
    (Δ.initial q hq).memberWeakClass j ≠ (Δ.terminal q hqm).memberWeakClass 0 := by
  have hb : (Δ.initial q hq).baseClass = (Δ.terminal q hqm).baseClass := by
    unfold KPCuspidalSegment.baseClass KPCuspidalSegment.initial KPCuspidalSegment.terminal
    rfl
  have hs : (Δ.initial q hq).val.start = Δ.val.start := rfl
  have hs' : (Δ.terminal q hqm).val.start = Δ.val.start + (q : ℤ) := rfl
  refine KPCuspidalSegment.memberWeakClass_ne_of_start_add_ne (Δ := Δ.initial q hq)
    (Δ' := Δ.terminal q hqm) (i := j) (j := 0) hb rfl rfl ?_
  rw [hs, hs']
  omega

/-- If every weak cuspidal support of `X` consists of weak classes of members of the initial
subsegment `[a, a + q - 1]_ρ` of `Δ₁ = [a, b]_ρ` (`0 < q < b - a + 1`) and of members of `Δ₂`,
and no member of `Δ₂` has the weak class of `ρν_ρ^{a+q}`, the first member of `[a + q, b]_ρ`, then
`X` avoids that class. -/
theorem KPWeakSupportInSegmentMembers.kpAvoidsWeakClass_initial
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} {q : ℕ} (hq : 0 < q)
    (hqm : q < Δ₁.val.length) {N : ℕ}
    {X : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε}
    (hX : KPWeakSupportInSegmentMembers (Δ₁.initial q hq) Δ₂ X)
    (h₂ : ∀ l : Fin Δ₂.val.shape.length,
      Δ₂.memberWeakClass l ≠ (Δ₁.terminal q hqm).memberWeakClass 0) :
    KPAvoidsWeakClass hn hA K H c D ε X ((Δ₁.terminal q hqm).memberWeakClass 0) :=
  hX.kpAvoidsWeakClass (fun l => Δ₁.initial_memberWeakClass_ne_terminal_zero hq hqm l.isLt) h₂

omit [NeZero n] in
/-- If every class of every weak cuspidal support of `ρ` is `x` and `X` avoids `x`, the pair
`(X, ρ)` has disjoint weak cuspidal supports. -/
theorem kpWeakCuspidalSupportsDisjoint_pair_of_concentrated_right {d t N : ℕ} (hd : 0 < d)
    (ht : 0 < t) (h : t + d = N)
    {ρ : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    {x : KPWeakClass hn K H c D ε}
    (hρx : ∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε ρ S → ∀ y ∈ S, y = x)
    {X : KPGenuineSmoothRep.{u, u} ((K t).pointwiseMul (determinantTwist H c)) (D t).topology ε}
    (hX : KPAvoidsWeakClass hn hA K H c D ε X x) :
    KPWeakCuspidalSupportsDisjoint (hn := hn) (hA := hA) (BlockShape.ofPair t d ht hd h)
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ht hd h X ρ) := by
  intro i j hij S T hS hT y hyS hyT
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact hX S hS (hρx T hT y hyT ▸ hyS)
  · exact hX T hT (hρx S hS y hyS ▸ hyT)
  · exact hij rfl

omit [NeZero n] in
/-- Under the support criterion, if every class of every weak cuspidal support of the
irreducible `ρ` is `x` and the irreducible `X` avoids `x`, the pair `(X, ρ)` satisfies the
Jacquet multiplicity-one condition `IsKPProductJacquetMultiplicityOne`. -/
theorem KPJacquetInductionSupportCriterionFor.isKPProductJacquetMultiplicityOne_of_concentrated_right
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε) {d t N : ℕ} (hd : 0 < d)
    (ht : 0 < t) (h : t + d = N)
    {ρ : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    (hρ : letI := (D d).topology; ρ.obj.IsIrreducible) {x : KPWeakClass hn K H c D ε}
    (hρx : ∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε ρ S → ∀ y ∈ S, y = x)
    {X : KPGenuineSmoothRep.{u, u} ((K t).pointwiseMul (determinantTwist H c)) (D t).topology ε}
    (hXirr : letI := (D t).topology; X.obj.IsIrreducible)
    (hX : KPAvoidsWeakClass hn hA K H c D ε X x)
    (ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ) :
    IsKPProductJacquetMultiplicityOne hn hA K H c D ε (BlockShape.ofPair t d ht hd h)
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ht hd h X ρ) ω := by
  intro m τ hτ
  have hπ : ∀ i, letI := (D ((BlockShape.ofPair t d ht hd h).size i)).topology
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ht hd h X ρ
          i).obj.IsIrreducible := by
    intro i
    fin_cases i
    exacts [hXirr, hρ]
  exact (hcrit.multiplicityOne_of_disjoint Nat.zero_lt_two hπ
    (kpWeakCuspidalSupportsDisjoint_pair_of_concentrated_right hd ht h hρx hX) m ω τ hτ).1

omit [NeZero n] in
/-- Every class of every weak cuspidal support of a representation `Z([b, b]_ρ)_ω` of the
one-member terminal subsegment `[a + q, b]_ρ` (`b - a = q`) of `[a, b]_ρ` is the weak class of
its member `ρν_ρ^b`. -/
theorem IsKPSegmentSocle.terminal_last_concentrated (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) {q : ℕ} (hqm : q < Δ.val.length)
    (hlast : Δ.val.length = q + 1)
    {ω : Subgroup.center ((K (Δ.val.terminal q hqm).degree).pointwiseMul
      (determinantTwist H c)).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u}
      ((K (Δ.val.terminal q hqm).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.val.terminal q hqm).degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε (Δ.val.terminal q hqm) ω Z) :
    ∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε Z S →
      ∀ y ∈ S, y = (Δ.terminal q hqm).memberWeakClass 0 := by
  intro S hS y hy
  obtain ⟨l, rfl⟩ := IsKPSegmentSocle.mem_isKPWeakCuspidalSupport hfac
    (Δ.terminal q hqm) hZ hS hy
  have hl : (l : ℕ) = 0 := by
    have hlt : (l : ℕ) < Δ.val.length - q := l.isLt
    omega
  change (Δ.terminal q hqm).memberWeakClass (l : ℕ) = (Δ.terminal q hqm).memberWeakClass 0
  rw [hl]

end Langlands.KazhdanPatterson
