import Langlands.Covering.KazhdanPatterson.KPSegmentPeelStep
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCentralCharacters
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductExistence

/-! # Commuting segment representations

`KPSegmentsCommute Δ₁ Δ₂` says that for all representations `Z₁ = Z(Δ₁)_{ω₁}` and
`Z₂ = Z(Δ₂)_{ω₂}`, products of `(Z₁, Z₂)` and of `(Z₂, Z₁)` at the same central character are
irreducible and isomorphic. A product of irreducible factors exists at some central character
(`KPProductCalculus.exists_character_isKPInducedProduct`), so commuting segments give an
irreducible product of `Z₁` and `Z₂` in both orders (`KPProductCalculus.exists_isKPCommutingProduct`).
With this, the two peeling steps of module `KPSegmentPeelStep` (forms of the peeling in the proof
of Lapid and Mínguez, Lemma A.7, under additional avoidance hypotheses) become statements
about `KPSegmentsCommute` (`KPProductCalculus.segmentsCommute_of_peel` and
`KPProductCalculus.segmentsCommute_of_peelEnd`), given that every cuspidal segment has a
representation `Z(Δ)_ω` (`KPSegmentSocleExistsFor`, which holds for the Kazhdan–Patterson covers
by Kaplan, Lapid and Zou, Proposition 7.2: `kpSegmentSocleExistsFor`). -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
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

/-- A product of irreducible factors along a block shape `B` exists at some central
character. -/
theorem KPProductCalculus.exists_character_isKPInducedProduct
    (hcalc : KPProductCalculus hn hA K H c D ε) {r : ℕ} (hr : 0 < r) (B : BlockShape r)
    (hB : 0 < B.length) {π : ∀ i : Fin B.length, 𝓡 (B.size i)}
    (hirr : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible) :
    ∃ (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ) (P : 𝓡 r),
      IsKPInducedProduct hn hA K H c D ε B hB π ω P := by
  obtain ⟨m, -⟩ := hcalc.mapData r hr B
  obtain ⟨ω, hω⟩ := exists_compatible_coveredLeviBlockPowerTensor B n (𝒢 r) hn (D r) ε
    (fun j => K (B.size j)) H c m hA (fun j => D (B.size j)) hB π hirr hr hcalc.skew
    hcalc.radical (hcalc.torus r) (fun j => hcalc.torus (B.size j))
  obtain ⟨τ, hτ⟩ := exists_isGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε
    (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π hirr ω hω
  exact ⟨ω, _, IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct hτ⟩

/-- A product of two irreducible factors `(x, y)` exists at some central character. -/
theorem KPProductCalculus.exists_character_pair (hcalc : KPProductCalculus hn hA K H c D ε)
    {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N) {x : 𝓡 a} {y : 𝓡 b}
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible) :
    ∃ (ω : Subgroup.center (𝒢 N).Extension →* ℂˣ) (P : 𝓡 N),
      IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
        (blockPairFamily (T := fun s => 𝓡 s) ha hb h x y) ω P :=
  hcalc.exists_character_isKPInducedProduct (by omega) _ _
    (blockPairFamily_isIrreducible ha hb h x y hx hy)

/-- If a product of the irreducible factors `(x, y)` exists at `ω`, so does a product of
`(y, x)`. -/
theorem KPProductCalculus.exists_pair_swap (hcalc : KPProductCalculus hn hA K H c D ε)
    {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N) (h' : b + a = N) {x : 𝓡 a} {y : 𝓡 b}
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P : 𝓡 N}
    (hP : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h x y) ω P) :
    ∃ P' : 𝓡 N, IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair b a hb ha h')
      Nat.zero_lt_two (blockPairFamily (T := fun s => 𝓡 s) hb ha h' y x) ω P' := by
  obtain ⟨hgen, hsc⟩ := hcalc.pair_scalar ha hb h hx hy hP
  exact hcalc.exists_pair hb ha h' hy hx hgen fun z => (hsc z).trans (mul_comm _ _)

variable (hn hA K H c D ε) in
/-- `Z(Δ₁)` and `Z(Δ₂)` commute: for all representations `Z₁ = Z(Δ₁)_{ω₁}` and
`Z₂ = Z(Δ₂)_{ω₂}` and every central character `ω`, products `P₁₂` of `(Z₁, Z₂)` and `P₂₁` of
`(Z₂, Z₁)` at `ω` are irreducible and isomorphic. -/
def KPSegmentsCommute (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) : Prop :=
  ∀ (ω₁ : Subgroup.center (𝒢 Δ₁.val.degree).Extension →* ℂˣ)
    (ω₂ : Subgroup.center (𝒢 Δ₂.val.degree).Extension →* ℂˣ)
    (Z₁ : 𝓡 Δ₁.val.degree) (Z₂ : 𝓡 Δ₂.val.degree),
    IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Z₁ →
    IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂ →
    ∀ {N : ℕ} (h : Δ₁.val.degree + Δ₂.val.degree = N)
      (h' : Δ₂.val.degree + Δ₁.val.degree = N)
      (ω : Subgroup.center (𝒢 N).Extension →* ℂˣ) (P₁₂ P₂₁ : 𝓡 N),
      IsKPInducedProduct hn hA K H c D ε
        (BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos h) Nat.zero_lt_two
        (blockPairFamily (T := fun s => 𝓡 s) Δ₁.val.degree_pos Δ₂.val.degree_pos h Z₁ Z₂)
        ω P₁₂ →
      IsKPInducedProduct hn hA K H c D ε
        (BlockShape.ofPair _ _ Δ₂.val.degree_pos Δ₁.val.degree_pos h') Nat.zero_lt_two
        (blockPairFamily (T := fun s => 𝓡 s) Δ₂.val.degree_pos Δ₁.val.degree_pos h' Z₂ Z₁)
        ω P₂₁ →
      (letI := (D N).topology; P₁₂.obj.IsIrreducible) ∧
        (letI := (D N).topology; P₂₁.obj.IsIrreducible) ∧ Nonempty (P₁₂ ≅ P₂₁)

omit [NeZero n] in
/-- Commutation of segment representations is symmetric. -/
theorem KPSegmentsCommute.symm {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (hcomm : KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂) :
    KPSegmentsCommute hn hA K H c D ε Δ₂ Δ₁ := by
  intro ω₂ ω₁ Z₂ Z₁ hZ₂ hZ₁ N h h' ω P₂₁ P₁₂ hP₂₁ hP₁₂
  obtain ⟨h₁, h₂, ⟨e⟩⟩ := hcomm ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ h' h ω P₁₂ P₂₁ hP₁₂ hP₂₁
  exact ⟨h₂, h₁, ⟨e.symm⟩⟩

/-- If `Z(Δ₁)` and `Z(Δ₂)` commute, then for all representations `Z₁ = Z(Δ₁)_{ω₁}` and
`Z₂ = Z(Δ₂)_{ω₂}` there is an irreducible `W` that is a product of `Z₁` and `Z₂` in both orders
at one central character. -/
theorem KPProductCalculus.exists_isKPCommutingProduct (hcalc : KPProductCalculus hn hA K H c D ε)
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (hcomm : KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂)
    {ω₁ : Subgroup.center (𝒢 Δ₁.val.degree).Extension →* ℂˣ}
    {ω₂ : Subgroup.center (𝒢 Δ₂.val.degree).Extension →* ℂˣ}
    {Z₁ : 𝓡 Δ₁.val.degree} {Z₂ : 𝓡 Δ₂.val.degree}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂) {N : ℕ}
    (h : Δ₁.val.degree + Δ₂.val.degree = N) (h' : Δ₂.val.degree + Δ₁.val.degree = N) :
    ∃ (ω : Subgroup.center (𝒢 N).Extension →* ℂˣ) (W : 𝓡 N),
      IsKPCommutingProduct hn hA K H c D ε Δ₁.val.degree_pos Δ₂.val.degree_pos h h' Z₁ Z₂
        ω W := by
  obtain ⟨ω, P, hP⟩ := hcalc.exists_character_pair Δ₁.val.degree_pos Δ₂.val.degree_pos h
    hZ₁.isIrreducible hZ₂.isIrreducible
  obtain ⟨P', hP'⟩ := hcalc.exists_pair_swap Δ₁.val.degree_pos Δ₂.val.degree_pos h h'
    hZ₁.isIrreducible hZ₂.isIrreducible hP
  obtain ⟨hirr, -, ⟨e⟩⟩ := hcomm ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ h h' ω P P' hP hP'
  exact ⟨ω, P, IsKPCommutingProduct.of_iso hP hP' hirr e⟩

variable (hn hA K H c D ε) in
/-- Every cuspidal segment `Δ` has a representation `Z(Δ)_ω` at some central character `ω`. -/
def KPSegmentSocleExistsFor : Prop :=
  ∀ Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε,
    ∃ (ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ) (Z : 𝓡 Δ.val.degree),
      IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z

/-- Peeling the beginning: let `Δ₁ = [a, b]_ρ` with `a < b` and `Δ₂` be cuspidal segments of
the same rank such that no member of `Δ₂` has the weak class of `ρν_ρ^a`. If `Z([a, a]_ρ)` and
`Z([a + 1, b]_ρ)` each commute with `Z(Δ₂)`, then `Z(Δ₁)` commutes with `Z(Δ₂)`. -/
theorem KPProductCalculus.segmentsCommute_of_peel (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hlen : 1 < Δ₁.val.length)
    (hrank : Δ₂.val.rank = Δ₁.val.rank)
    (havoid : ∀ l : Fin Δ₂.val.shape.length, Δ₂.memberWeakClass l ≠ Δ₁.memberWeakClass 0)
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
  exact hcalc.segmentPeelStep hcrit hfac hrev Δ₁ Δ₂ hlen hrank havoid hZ₁ hZ₂ hZI hZT _ _ _ _
    hN hN' hW hX hW₁ hW₂ hX₁ hX₂ hP₁₂ hP₂₁

/-- Peeling the end: let `Δ₁ = [a, b]_ρ` with `b - a = q > 0` and `Δ₂` be cuspidal segments of
the same rank such that no member of `Δ₂` has the weak class of `ρν_ρ^b`. If `Z([a, b - 1]_ρ)` and
`Z([b, b]_ρ)` each commute with `Z(Δ₂)`, then `Z(Δ₁)` commutes with `Z(Δ₂)`. -/
theorem KPProductCalculus.segmentsCommute_of_peelEnd (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) {q : ℕ} (hq : 0 < q)
    (hqm : q < Δ₁.val.length) (hlast : Δ₁.val.length = q + 1)
    (hrank : Δ₂.val.rank = Δ₁.val.rank)
    (havoid : ∀ l : Fin Δ₂.val.shape.length,
      Δ₂.memberWeakClass l ≠ (Δ₁.terminal q hqm).memberWeakClass 0)
    (hI : KPSegmentsCommute hn hA K H c D ε (Δ₁.initial q hq) Δ₂)
    (hT : KPSegmentsCommute hn hA K H c D ε (Δ₁.terminal q hqm) Δ₂) :
    KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ := by
  intro ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ N hN hN' ω P₁₂ P₂₁ hP₁₂ hP₂₁
  obtain ⟨ωI, ZI, hZI⟩ := hex (Δ₁.initial q hq)
  obtain ⟨ωT, ZT, hZT⟩ := hex (Δ₁.terminal q hqm)
  obtain ⟨ωW, W, hW, hW₁, hW₂⟩ :=
    hcalc.exists_isKPCommutingProduct hT hZT hZ₂ rfl (Nat.add_comm _ _)
  obtain ⟨ωX, X, hX, hX₁, hX₂⟩ :=
    hcalc.exists_isKPCommutingProduct hI hZI hZ₂ rfl (Nat.add_comm _ _)
  exact hcalc.segmentPeelEndStep hcrit hfac hrev Δ₁ Δ₂ hq hqm hlast hrank havoid hZ₁ hZ₂ hZI hZT
    _ _ _ _ hN hN' hW hX hW₁ hW₂ hX₁ hX₂ hP₁₂ hP₂₁

end Calculus

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

include hH hψ in
/-- For the Kazhdan–Patterson covers, every cuspidal segment has a representation `Z(Δ)_ω`, by
Kaplan, Lapid and Zou, Proposition 7.2 (`kpSegmentSocleHead`). -/
theorem kpSegmentSocleExistsFor :
    KPSegmentSocleExistsFor hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε := fun Δ =>
  (KPCuspidalSegment.exists_socle_head_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
      kpSegmentSocleHead Δ).imp fun _ hω => hω.imp fun _ hZL => hZL.elim fun _ h => h.1

end Family

end Langlands.KazhdanPatterson
