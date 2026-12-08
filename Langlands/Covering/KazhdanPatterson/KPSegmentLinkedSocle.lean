import Langlands.Covering.KazhdanPatterson.KPSegmentBaseAvoidance
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadSupport
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitProducts
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixDiagonal
import Langlands.Covering.KazhdanPatterson.KPSegmentAlignment
import Langlands.Covering.KazhdanPatterson.KPInductionSocleCosocleProof
import Langlands.Representation.Classification.MultiplicityOneConstituentProof
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle

/-! # Socles of products of juxtaposed segments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

section Calculus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
/-- Genuine smooth representations of the cover of `GL_s(F)`. -/
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

/-- An irreducible representation isomorphic to `D` occurs once in itself as a composition
factor isomorphic to `D`. -/
private theorem simpleMultiplicityOne' {G : Type u} [Group G] [TopologicalSpace G]
    {E D : SmoothRep.{0, u, u} ℂ G} (hE : E.IsIrreducible) (e : Nonempty (E ≅ D)) :
    HasJordanHolderMultiplicity E.obj D.obj 1 := by
  obtain ⟨f⟩ := e
  exact (irreducibleMultiplicity.2 ℂ G E.obj D.obj hE 1).mpr
    (Or.inl ⟨⟨SmoothRep.equivOfIso f⟩, rfl⟩)

/-- An irreducible subrepresentation that is the only irreducible subrepresentation up to
isomorphism, and occurs once in the composition series, is the irreducible socle. -/
private theorem isIrreducibleSocle_of_multiplicity' {G : Type u} [Group G] [TopologicalSpace G]
    {A Y : SmoothRep.{0, u, u} ℂ G}
    (hY : Y.IsIrreducible) (j : Y ⟶ A) (hj : Function.Injective (SmoothRep.hom j))
    (hA : HasJordanHolderMultiplicity A.obj Y.obj 1)
    (hiso : ∀ E : SmoothRep.{0, u, u} ℂ G, E.IsIrreducible →
      ∀ i : E ⟶ A, Function.Injective (SmoothRep.hom i) → Nonempty (E ≅ Y)) :
    Classification.IsIrreducibleSocle A.representation Y.representation := by
  let Fn : SmoothRep.{0, u, u} ℂ G ⥤ Rep.{u} ℂ G := SmoothRep.toRep
  let : Fn.Additive := ⟨fun {_ _} {_ _} => rfl⟩
  obtain ⟨_, _, _, _, _, _, _, huniq⟩ :=
    Classification.multiplicityOneSocleCore Fn A Y.obj hA ⟨Y, hY, j, hj⟩
      (fun E hE i hi => ⟨1, simpleMultiplicityOne' hE (hiso E hE i hi), Nat.zero_lt_one⟩)
  exact ⟨hY, SmoothRep.hom j, hj, fun W _ _ ρ hρ f hf =>
    (huniq W ρ hρ f hf).trans (huniq Y Y.representation hY (SmoothRep.hom j) hj).symm⟩

omit [NeZero n] in
/-- Two cuspidal segments have disjoint weak supports when no member of one has the
same weak class as a member of the other. -/
def KPCuspidalSegment.WeakSupportsDisjoint
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) : Prop :=
  ∀ (i : Fin Δ₁.val.shape.length) (j : Fin Δ₂.val.shape.length),
    Δ₁.memberWeakClass i ≠ Δ₂.memberWeakClass j

omit [NeZero n] in
/-- Two segment representations whose member weak classes are pairwise distinct have disjoint
weak cuspidal supports. -/
theorem kpWeakCuspidalSupportsDisjoint_segmentPair (hfac : KPTensorFactorsFor hn hA K H c D ε)
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (hne : Δ₁.WeakSupportsDisjoint Δ₂)
    {ω₁ : Subgroup.center (𝒢 Δ₁.val.degree).Extension →* ℂˣ}
    {ω₂ : Subgroup.center (𝒢 Δ₂.val.degree).Extension →* ℂˣ}
    {Z₁ : 𝓡 Δ₁.val.degree} {Z₂ : 𝓡 Δ₂.val.degree}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂) {N : ℕ}
    (h : Δ₁.val.degree + Δ₂.val.degree = N) :
    KPWeakCuspidalSupportsDisjoint (hn := hn) (hA := hA)
      (BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos h)
      (blockPairFamily (T := fun s => 𝓡 s) Δ₁.val.degree_pos Δ₂.val.degree_pos h Z₁ Z₂) := by
  intro i j hij S T hS hT y hyS hyT
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · rw [IsKPSegmentSocle.isKPWeakCuspidalSupport_eq hfac Δ₁ hZ₁ hS] at hyS
    rw [IsKPSegmentSocle.isKPWeakCuspidalSupport_eq hfac Δ₂ hZ₂ hT] at hyT
    obtain ⟨l₁, -, hl₁⟩ := Multiset.mem_map.mp hyS
    obtain ⟨l₂, -, hl₂⟩ := Multiset.mem_map.mp hyT
    exact hne l₁ l₂ (hl₁.trans hl₂.symm)
  · rw [IsKPSegmentSocle.isKPWeakCuspidalSupport_eq hfac Δ₂ hZ₂ hS] at hyS
    rw [IsKPSegmentSocle.isKPWeakCuspidalSupport_eq hfac Δ₁ hZ₁ hT] at hyT
    obtain ⟨l₂, -, hl₂⟩ := Multiset.mem_map.mp hyS
    obtain ⟨l₁, -, hl₁⟩ := Multiset.mem_map.mp hyT
    exact hne l₁ l₂ (hl₁.trans hl₂.symm)
  · exact hij rfl

omit [NeZero n] in
/-- A product of two segment representations whose member weak classes are pairwise distinct has
the supplied irreducible subrepresentation as its irreducible socle. -/
theorem KPProductCalculus.isIrreducibleSocle_segmentPair_of_ne
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (hne : Δ₁.WeakSupportsDisjoint Δ₂)
    {ω₁ : Subgroup.center (𝒢 Δ₁.val.degree).Extension →* ℂˣ}
    {ω₂ : Subgroup.center (𝒢 Δ₂.val.degree).Extension →* ℂˣ}
    {Z₁ : 𝓡 Δ₁.val.degree} {Z₂ : 𝓡 Δ₂.val.degree}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂) {N : ℕ}
    (h : Δ₁.val.degree + Δ₂.val.degree = N)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P : 𝓡 N}
    (hP : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) Δ₁.val.degree_pos Δ₂.val.degree_pos h Z₁ Z₂) ω P)
    {Y : 𝓡 N} (hY : letI := (D N).topology; Y.obj.IsIrreducible)
    (hYP : letI := (D N).topology; Y.obj.IsSubrepresentation P.obj) :
    letI := (D N).topology
    Classification.IsIrreducibleSocle P.obj.representation Y.obj.representation := by
  let := (D N).topology
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
  have hπ : ∀ i, letI := (D ((BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos
      h).size i)).topology
      ((blockPairFamily (T := fun s => 𝓡 s) Δ₁.val.degree_pos Δ₂.val.degree_pos h Z₁ Z₂)
        i).obj.IsIrreducible := by
    intro i
    fin_cases i
    exacts [IsKPSegmentSocle.isIrreducible hZ₁, IsKPSegmentSocle.isIrreducible hZ₂]
  have hmult := (hcrit.multiplicityOne_of_disjoint Nat.zero_lt_two hπ
    (kpWeakCuspidalSupportsDisjoint_segmentPair hfac hne hZ₁ hZ₂ h) m ω τ hτ).1
  obtain ⟨X, hX, ⟨jX, hjX⟩, hXiso, hXm⟩ :=
    kpNormalizedInduction_socle_of_jacquetMultiplicityOne (𝒢 N) (D N) hn ε _ τ hτ.1 hmult
  have hsoc := isIrreducibleSocle_of_multiplicity' hX jX hjX hXm
    (fun E hE i hi => hXiso E hE ⟨i, hi⟩)
  let e' := (ObjectProperty.ι _).mapIso e
  obtain ⟨jY, hjY⟩ := hYP
  obtain ⟨f⟩ := hXiso Y.obj hY
    ⟨jY ≫ e'.inv, (SmoothRep.equivOfIso e'.symm).injective.comp hjY⟩
  exact (hsoc.of_equiv (SmoothRep.equivOfIso e')).of_targetEquiv
    (SmoothRep.equivOfIso f.symm)

/-- A variant of `KPProductCalculus.isIrreducibleSocle_segmentPair_of_ne`: an irreducible
subrepresentation of one product of the two segment representations is the irreducible socle of
every product of them at the same character. -/
theorem KPProductCalculus.isIrreducibleSocle_segmentPair_of_ne_of_sub
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (hne : Δ₁.WeakSupportsDisjoint Δ₂)
    {ω₁ : Subgroup.center (𝒢 Δ₁.val.degree).Extension →* ℂˣ}
    {ω₂ : Subgroup.center (𝒢 Δ₂.val.degree).Extension →* ℂˣ}
    {Z₁ : 𝓡 Δ₁.val.degree} {Z₂ : 𝓡 Δ₂.val.degree}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂) {N : ℕ}
    (h : Δ₁.val.degree + Δ₂.val.degree = N) (hN : 0 < N)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P I : 𝓡 N}
    (hP : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) Δ₁.val.degree_pos Δ₂.val.degree_pos h Z₁ Z₂) ω P)
    (hI : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) Δ₁.val.degree_pos Δ₂.val.degree_pos h Z₁ Z₂) ω I)
    {Y : 𝓡 N} (hY : letI := (D N).topology; Y.obj.IsIrreducible)
    (hYI : letI := (D N).topology; Y.obj.IsSubrepresentation I.obj) :
    letI := (D N).topology
    Classification.IsIrreducibleSocle P.obj.representation Y.obj.representation := by
  let := (D N).topology
  have hπ : ∀ i, letI := (D ((BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos
      h).size i)).topology
      ((blockPairFamily (T := fun s => 𝓡 s) Δ₁.val.degree_pos Δ₂.val.degree_pos h Z₁ Z₂)
        i).obj.IsIrreducible := by
    intro i
    fin_cases i
    exacts [IsKPSegmentSocle.isIrreducible hZ₁, IsKPSegmentSocle.isIrreducible hZ₂]
  obtain ⟨e⟩ := IsKPInducedProduct.nonempty_iso hπ hN hcalc.skew hcalc.radical hcalc.torus hI hP
  let e' := (ObjectProperty.ι _).mapIso e
  obtain ⟨j, hj⟩ := hYI
  exact KPProductCalculus.isIrreducibleSocle_segmentPair_of_ne hcrit hfac hne hZ₁ hZ₂ h hP hY
    ⟨j ≫ e'.hom, (SmoothRep.equivOfIso e').injective.comp hj⟩

/-- For `0 < q < b - a + 1`, no member of `[a, a + q - 1]_ρ` has the weak class of a member of
`[a + q, b]_ρ`. -/
theorem KPCuspidalSegment.initial_memberWeakClass_ne_terminal
    (U : KPCuspidalSegment.{u, u} hn hA K H c D ε) {q : ℕ} (hq : 0 < q) (hqm : q < U.val.length)
    {i j : ℕ} (hi : i < q) :
    (U.initial q hq).memberWeakClass i ≠ (U.terminal q hqm).memberWeakClass j := by
  have hb : (U.initial q hq).baseClass = (U.terminal q hqm).baseClass := by
    unfold KPCuspidalSegment.baseClass KPCuspidalSegment.initial KPCuspidalSegment.terminal
    rfl
  have hs₁ : (U.initial q hq).val.start = U.val.start := rfl
  have hs₂ : (U.terminal q hqm).val.start = U.val.start + (q : ℤ) := rfl
  refine KPCuspidalSegment.memberWeakClass_ne_of_start_add_ne (Δ := U.initial q hq)
    (Δ' := U.terminal q hqm) (i := i) (j := j) hb rfl rfl ?_
  rw [hs₁, hs₂]
  omega

/-- Let `U = [a, b]_ρ` be a cuspidal segment and `0 < q < b - a + 1`. A representation
`Z(U)_ω` is the irreducible socle of every product
`(Z([a, a + q - 1]_ρ) × Z([a + q, b]_ρ))_ω` at the same character `ω`. -/
theorem KPProductCalculus.isIrreducibleSocle_initialSplit
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (U : KPCuspidalSegment.{u, u} hn hA K H c D ε) (q : ℕ) (hq : 0 < q)
    (hqm : q < U.val.length)
    {ω : Subgroup.center (𝒢 U.val.degree).Extension →* ℂˣ}
    {ωI : Subgroup.center (𝒢 (U.val.initial q hq).degree).Extension →* ℂˣ}
    {ωT : Subgroup.center (𝒢 (U.val.terminal q hqm).degree).Extension →* ℂˣ}
    {Z : 𝓡 U.val.degree} {ZI : 𝓡 (U.val.initial q hq).degree}
    {ZT : 𝓡 (U.val.terminal q hqm).degree}
    (hZ : IsKPSegmentSocle hn hA K H c D ε U.val ω Z)
    (hZI : IsKPSegmentSocle hn hA K H c D ε (U.val.initial q hq) ωI ZI)
    (hZT : IsKPSegmentSocle hn hA K H c D ε (U.val.terminal q hqm) ωT ZT)
    {P : 𝓡 U.val.degree}
    (hP : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ (U.val.initial q hq).degree_pos (U.val.terminal q hqm).degree_pos
        (U.val.initial_degree_add_terminal_degree q hq hqm)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) (U.val.initial q hq).degree_pos
        (U.val.terminal q hqm).degree_pos (U.val.initial_degree_add_terminal_degree q hq hqm)
        ZI ZT) ω P) :
    letI := (D U.val.degree).topology
    Classification.IsIrreducibleSocle P.obj.representation Z.obj.representation := by
  have hI := hcalc.exists_initialSplit_product U.val U.property.1.1 U.property.1.2 q hq hqm
    hZ hZI hZT
  obtain ⟨I, hI, hZsub⟩ := hI
  exact KPProductCalculus.isIrreducibleSocle_segmentPair_of_ne_of_sub (Δ₁ := U.initial q hq)
    (Δ₂ := U.terminal q hqm) hcalc hcrit hfac
    (fun l₁ _ => U.initial_memberWeakClass_ne_terminal hq hqm l₁.isLt) hZI hZT
    (U.val.initial_degree_add_terminal_degree q hq hqm) U.val.degree_pos hP hI
    (IsKPSegmentSocle.isIrreducible hZ) hZsub

omit [NeZero n] in
/-- Weak equivalence to a cuspidal segment depends only on the support of that segment. -/
theorem KPCuspidalSegment.IsWeaklyEquivalent.of_support_eq_right
    {Δ Γ Γ' : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ.IsWeaklyEquivalent Γ)
    (hs : Γ.val.support = Γ'.val.support) : Δ.IsWeaklyEquivalent Γ' := by
  obtain ⟨A, B, hr, h₁, h₂, hst, hl, hw⟩ := h
  exact ⟨A, B, hr, h₁, h₂.trans hs, hst, hl, hw⟩

omit [NeZero n] in
/-- Transport of a product of two factors along equalities of the two block degrees and along
two successive equalities of the total degree. -/
theorem IsKPInducedProduct.pair_transport {a b N M a' b' N' : ℕ} {ha : 0 < a} {hb : 0 < b}
    {h : a + b = N} (ha' : 0 < a') (hb' : 0 < b') (h' : a' + b' = N')
    (e₁ : a = a') (e₂ : b = b') (e : N = M) (e' : M = N')
    {X : 𝓡 a} {Y : 𝓡 b} {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P : 𝓡 N}
    (hP : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h X Y) ω P) :
    IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a' b' ha' hb' h') Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ha' hb' h'
        (Eq.ndrec (motive := fun s => 𝓡 s) X e₁) (Eq.ndrec (motive := fun s => 𝓡 s) Y e₂))
      (Eq.ndrec (motive := fun s => Subgroup.center (𝒢 s).Extension →* ℂˣ)
        (Eq.ndrec (motive := fun s => Subgroup.center (𝒢 s).Extension →* ℂˣ) ω e) e')
      (Eq.ndrec (motive := fun s => 𝓡 s) (Eq.ndrec (motive := fun s => 𝓡 s) P e) e') := by
  subst e₁ e₂ e e'
  exact hP

omit [NeZero n] in
/-- An irreducible socle relation transported back along equalities of degrees. -/
theorem isIrreducibleSocle_of_ndrec {N A B : ℕ} (hAN : A = N) (hAB : A = B) {P : 𝓡 N}
    {Z : 𝓡 A}
    (h : letI := (D B).topology
      Classification.IsIrreducibleSocle
        (Eq.ndrec (motive := fun s => 𝓡 s) (Eq.ndrec (motive := fun s => 𝓡 s) P hAN.symm)
          hAB).obj.representation
        (Eq.ndrec (motive := fun s => 𝓡 s) Z hAB).obj.representation) :
    letI := (D N).topology
    Classification.IsIrreducibleSocle P.obj.representation
      (Eq.ndrec (motive := fun s => 𝓡 s) Z hAN).obj.representation := by
  subst hAN hAB
  exact h

/-- Let `U₀ = [a, b]_ρ` be a cuspidal segment and `0 < q < b - a + 1`, and let `Δ₁`, `Δ₂` and
`U` be cuspidal segments weakly equivalent to `[a, a + q - 1]_ρ`, `[a + q, b]_ρ` and `U₀`. If
`deg U = N`, then every representation `Z(U)` at a character `ω` of the centre of the cover of
`GL_N(F)` (transported to `deg U`) is the irreducible socle of every product
`(Z(Δ₁) × Z(Δ₂))_ω`. -/
theorem KPProductCalculus.isIrreducibleSocle_of_weaklyEquivalent_split
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (U₀ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (q : ℕ) (hq : 0 < q)
    (hqm : q < U₀.val.length)
    {Δ₁ Δ₂ U : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (w₁ : Δ₁.IsWeaklyEquivalent (U₀.initial q hq))
    (w₂ : Δ₂.IsWeaklyEquivalent (U₀.terminal q hqm)) (wU : U.IsWeaklyEquivalent U₀)
    {ω₁ : Subgroup.center (𝒢 Δ₁.val.degree).Extension →* ℂˣ}
    {ω₂ : Subgroup.center (𝒢 Δ₂.val.degree).Extension →* ℂˣ}
    {Z₁ : 𝓡 Δ₁.val.degree} {Z₂ : 𝓡 Δ₂.val.degree}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂) {N : ℕ}
    (h : Δ₁.val.degree + Δ₂.val.degree = N)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P : 𝓡 N}
    (hP : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) Δ₁.val.degree_pos Δ₂.val.degree_pos h Z₁ Z₂) ω P)
    (hUN : U.val.degree = N) {ZU : 𝓡 U.val.degree}
    (hZU : IsKPSegmentSocle hn hA K H c D ε U.val
      (Eq.ndrec (motive := fun s => Subgroup.center (𝒢 s).Extension →* ℂˣ) ω hUN.symm) ZU) :
    letI := (D N).topology
    Classification.IsIrreducibleSocle P.obj.representation
      (Eq.ndrec (motive := fun s => 𝓡 s) ZU hUN).obj.representation := by
  have hZI := (w₁.constituents hUnique ω₁ Z₁).1 hZ₁
  have hZT := (w₂.constituents hUnique ω₂ Z₂).1 hZ₂
  have hZ₀ := (wU.constituents hUnique _ ZU).1 hZU
  have hP' := IsKPInducedProduct.pair_transport (U₀.val.initial q hq).degree_pos
    (U₀.val.terminal q hqm).degree_pos (U₀.val.initial_degree_add_terminal_degree q hq hqm)
    w₁.degree_eq w₂.degree_eq hUN.symm wU.degree_eq hP
  have hsoc := KPProductCalculus.isIrreducibleSocle_initialSplit hcalc hcrit hfac U₀ q hq hqm
    hZ₀ hZI hZT hP'
  exact isIrreducibleSocle_of_ndrec hUN wU.degree_eq hsoc

end Calculus

end Langlands.KazhdanPatterson
