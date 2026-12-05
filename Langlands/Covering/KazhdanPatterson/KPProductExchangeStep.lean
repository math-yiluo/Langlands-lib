import Langlands.Covering.KazhdanPatterson.KPTripleProducts
import Langlands.Covering.KazhdanPatterson.KPInductionSocleCosocleProof
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCoarseCompatibility
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons
import Langlands.Covering.KazhdanPatterson.CoverCuspidalSupportReduction
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact
import Langlands.Representation.Classification.ConstituentCompatibilityAlgebraicProof
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitCompatibility

/-! # Exchanging the factors of a product of two genuine representations

The exchange step behind the irreducibility of products of two segment representations
(Lapid and Mínguez, 2016, Lemma A.7; Kaplan, Lapid and Zou, Proposition 7.4): if `π₁` is an
irreducible subrepresentation of `ρ × Y` and an irreducible quotient of `Y × ρ`, and the products
`ρ × π₂`, `π₂ × ρ`, `Y × π₂`, `π₂ × Y` are irreducible with `ρ × π₂ ≅ π₂ × ρ` and
`Y × π₂ ≅ π₂ × Y`, then multiplicity one of `ρ ⊗ (Y × π₂)` in the Jacquet module of
`ρ × (Y × π₂)` makes `π₁ × π₂` and `π₂ × π₁` irreducible and isomorphic
(`KPProductCalculus.exchange`).

Products are taken in the sense of `IsKPInducedProduct`, for any family of cocycles satisfying
`KPProductCalculus`: induction in stages, induction along one block, Corollary 5.5 of Kaplan,
Lapid and Zou, and the facts about the pairing `H` and the comparisons of cocycles used to
compute central characters. `kpProductCalculus` supplies them for the Kazhdan–Patterson covers
from `KPProductAssociativityStatement` and `KPOneBlockProductStatement`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open CuspidalSupport.LeviAdmissibility (oneBlock)
open Langlands.Classification (HasScalarCharacter)
open Aubert.General (isUnimodularModulus_of_isLimitOfCompactSubgroups)

attribute [local instance] trivialCoefficientAction

universe u

section Calculus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The facts about a family of cocycles `K s`, splitting data `D` and a faithful character `ε`
used to compute with products: induction in stages (`KPProductAssociativityFor`), induction
along one block (`KPOneBlockProductFor`), Corollary 5.5 of Kaplan, Lapid and Zou
(`KPProductIrreducibilityCriterionFor`), the skew law and the radical of the pairing `H`, the
torus formula for the twisted cocycles, and comparisons with trivial cochain for every block
shape of positive rank. -/
structure KPProductCalculus : Prop where
  assoc : KPProductAssociativityFor hn hA K H c D ε
  oneBlockProduct : KPOneBlockProductFor hn hA K H c D ε
  criterion : KPProductIrreducibilityCriterionFor hn hA K H c D ε
  skew : ∀ a b, H b a = (H a b)⁻¹
  radical : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a
  torus : ∀ s (t v : Fin s → Fˣ),
    (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
      torusPairing H c t v
  mapData : ∀ r, 0 < r → ∀ B : BlockShape r,
    ∃ m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      (B.leviEmbedding F), ∀ g, m.cochain g = 1

end Calculus

/-- The Kazhdan–Patterson cocycles with parameter `c` satisfy `KPProductCalculus`, given the
induction-in-stages and one-block statements. -/
theorem kpProductCalculus
    (hAssoc : KPProductAssociativityStatement.{u}) (hOne : KPOneBlockProductStatement.{u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (c : ℤ)
    (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
    (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
    (D : ∀ s, LocalSplitData (projection
      ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    KPProductCalculus hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε where
  assoc := kpProductAssociativityFor_of_statement hAssoc F n hζ hn hA H hH c hc ψ hψ D ε
  oneBlockProduct := kpOneBlockProductFor_of_statement hOne F n hζ hn hA H hH c hc ψ hψ D ε
  criterion := kpProductIrreducibilityCriterionFor F n hζ hn hA H hH c hc ψ hψ D ε
  skew := kpHilbertPairing_skew hζ H hH
  radical := kpHilbertPairing_radical hζ H hH
  torus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  mapData := fun _ hr B =>
    ⟨kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr B, fun _ => rfl⟩

section Helpers

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

namespace IsKPInducedProduct

variable {r : ℕ} {B : BlockShape r} {hB : 0 < B.length}
  {π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u}
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (D (B.size i)).topology ε}
  {ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
  {P : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε}

/-- A product has finite length. -/
theorem hasFiniteLength (h : IsKPInducedProduct hn hA K H c D ε B hB π ω P) :
    letI := (D r).topology
    P.obj.HasFiniteLength := by
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := h
  let : TopologicalSpace ((K r).pointwiseMul (determinantTwist H c)).Extension := (D r).topology
  let : IsTopologicalGroup ((K r).pointwiseMul (determinantTwist H c)).Extension :=
    (D r).isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace ((K r).pointwiseMul (determinantTwist H c)).Extension :=
    (D r).locallyCompactSpace
  let : NonarchimedeanGroup ((K r).pointwiseMul (determinantTwist H c)).Extension :=
    (D r).nonarchimedeanGroup
  have hUc := kpParabolic_radical_isLimitOfCompactSubgroups
    ((K r).pointwiseMul (determinantTwist H c)) (D r) hn B
  have hδ := isUnimodularModulus_of_isLimitOfCompactSubgroups
    (kpParabolicTriple ((K r).pointwiseMul (determinantTwist H c)) (D r) hn B).U
    (kpParabolicTriple ((K r).pointwiseMul (determinantTwist H c)) (D r) hn B).closed_U hUc
  have hP := SmoothRep.hasFiniteLength_of_iso
    ((kpParabolicTriple ((K r).pointwiseMul (determinantTwist H c)) (D r) hn
      B).trivialRadicalNormalizedInductionIso hδ τ.obj).symm
    (kpParabolic_normalizedInduction_hasFiniteLength
      ((K r).pointwiseMul (determinantTwist H c)) (D r) hn B τ.obj hτ.1)
  exact SmoothRep.hasFiniteLength_of_iso ((ObjectProperty.ι _).mapIso e) hP

/-- A product in positive rank is nonzero. -/
theorem nontrivial (h : IsKPInducedProduct hn hA K H c D ε B hB π ω P) (hr : 0 < r) :
    letI := (D r).topology
    Nontrivial P.obj := by
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := h
  let := (D r).topology
  have : Nontrivial τ.obj := CuspidalSupportReduction.nontrivial_of_isIrreducible hτ.1
  have hnt : Nontrivial ((kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r)
      hn ε B).obj τ).obj := kpNormalizedInduction_nontrivial _ (D r) hn ε B hr τ
  exact @Function.Injective.nontrivial _ _ hnt _
    (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e)).injective

end IsKPInducedProduct

end Helpers

section Scalars

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
/-- Genuine smooth representations of the cover of `GL_s(F)`. -/
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

namespace IsKPInducedProduct

omit [NeZero n] in
/-- On an irreducible subrepresentation `V` of a product at `ω`, the lift of `a ^ n I` acts by
the value of `ω` at it. -/
theorem kpScalarPowerValue_of_isSubrepresentation {r : ℕ} {B : BlockShape r}
    {hB : 0 < B.length} {π : ∀ i : Fin B.length, 𝓡 (B.size i)}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P : 𝓡 r}
    (h : IsKPInducedProduct hn hA K H c D ε B hB π ω P) {V : 𝓡 r}
    (hV : letI := (D r).topology; V.obj.IsIrreducible)
    (hVP : letI := (D r).topology; V.obj.IsSubrepresentation P.obj) (a : Fˣ) :
    kpScalarPowerValue V a =
      (ω ⟨scalarPowerLift (𝒢 r) n a, scalarPowerLift_mem_center (𝒢 r) n hA a⟩ : ℂ) := by
  let := (D r).topology
  obtain ⟨f, hf⟩ := hVP
  exact kpScalarPowerValue_eq_character V hV ω
    (h.hasScalarCharacter.of_injective (SmoothRep.hom f) hf) hA a

omit [NeZero n] in
/-- On an irreducible quotient `V` of a product at `ω`, the lift of `a ^ n I` acts by the value
of `ω` at it. -/
theorem kpScalarPowerValue_of_isQuotient {r : ℕ} {B : BlockShape r}
    {hB : 0 < B.length} {π : ∀ i : Fin B.length, 𝓡 (B.size i)}
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P : 𝓡 r}
    (h : IsKPInducedProduct hn hA K H c D ε B hB π ω P) {V : 𝓡 r}
    (hV : letI := (D r).topology; V.obj.IsIrreducible)
    (hVP : letI := (D r).topology; V.obj.IsQuotient P.obj) (a : Fˣ) :
    kpScalarPowerValue V a =
      (ω ⟨scalarPowerLift (𝒢 r) n a, scalarPowerLift_mem_center (𝒢 r) n hA a⟩ : ℂ) := by
  let := (D r).topology
  obtain ⟨f, hf⟩ := hVP
  exact kpScalarPowerValue_eq_character V hV ω
    (h.hasScalarCharacter.of_surjective (SmoothRep.hom f) hf) hA a

end IsKPInducedProduct

omit [NeZero n] in
/-- The product of the block scalars of a pair family. -/
theorem prod_kpBlockScalar_ofPair {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (x : 𝓡 a) (y : 𝓡 b) (z : Fˣ) :
    ∏ i, kpBlockScalar (BlockShape.ofPair a b ha hb h)
        (blockPairFamily (T := fun s => 𝓡 s) ha hb h x y) z i =
      kpScalarPowerValue x z * kpScalarPowerValue y z := by
  exact (Fin.prod_univ_two fun i : Fin 2 => kpBlockScalar (BlockShape.ofPair a b ha hb h)
    (blockPairFamily (T := fun s => 𝓡 s) ha hb h x y) z i).trans rfl

omit [NeZero n] in
/-- The product of the block scalars of a triple family. -/
theorem prod_kpBlockScalar_ofTriple {N a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h : a + b + d = N) (x : 𝓡 a) (y : 𝓡 b) (w : 𝓡 d) (z : Fˣ) :
    ∏ i, kpBlockScalar (BlockShape.ofTriple a b d ha hb hd h)
        (blockTripleFamily (T := fun s => 𝓡 s) ha hb hd h x y w) z i =
      kpScalarPowerValue x z * kpScalarPowerValue y z * kpScalarPowerValue w z := by
  exact (Fin.prod_univ_three fun i : Fin 3 => kpBlockScalar (BlockShape.ofTriple a b d ha hb hd h)
    (blockTripleFamily (T := fun s => 𝓡 s) ha hb hd h x y w) z i).trans rfl

omit [NeZero n] in
/-- The factors of an irreducible triple family are irreducible. -/
theorem blockTripleFamily_isIrreducible {N a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h : a + b + d = N) {x : 𝓡 a} {y : 𝓡 b} {w : 𝓡 d}
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible)
    (hw : letI := (D d).topology; w.obj.IsIrreducible) :
    ∀ i, letI := (D ((BlockShape.ofTriple a b d ha hb hd h).size i)).topology
      (blockTripleFamily (T := fun s => 𝓡 s) ha hb hd h x y w i).obj.IsIrreducible := by
  intro i
  fin_cases i
  exacts [hx, hy, hw]

namespace KPProductCalculus

/-- A product of irreducible factors along `B` exists at every genuine character `ω` of the
centre whose value at the lift of `a ^ n I` is the product of the block scalars. -/
theorem exists_isKPInducedProduct (hcalc : KPProductCalculus hn hA K H c D ε) {r : ℕ}
    (hr : 0 < r) (B : BlockShape r) (hB : 0 < B.length) {π : ∀ i : Fin B.length, 𝓡 (B.size i)}
    (hirr : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ}
    (hgen : ∀ a, ω ⟨inl (𝒢 r) a, (𝒢 r).inl_mem_center a⟩ = ε.val a)
    (hscalar : ∀ a : Fˣ,
      (ω ⟨scalarPowerLift (𝒢 r) n a, scalarPowerLift_mem_center (𝒢 r) n hA a⟩ : ℂ) =
        ∏ i, kpBlockScalar B π a i) :
    ∃ P, IsKPInducedProduct hn hA K H c D ε B hB π ω P := by
  obtain ⟨m, hm⟩ := hcalc.mapData r hr B
  exact IsKPInducedProduct.exists_of_blockScalar m hm hr hirr hcalc.skew hcalc.radical
    (hcalc.torus r) hgen hscalar

/-- An irreducible genuine representation is the product of its one-term family along the
one-block shape, at its central character. -/
theorem exists_oneBlock_self (hcalc : KPProductCalculus hn hA K H c D ε) {d : ℕ} (hd : 0 < d)
    {z : 𝓡 d} (hz : letI := (D d).topology; z.obj.IsIrreducible) :
    ∃ ω₃, IsKPInducedProduct hn hA K H c D ε (oneBlock d hd) Nat.one_pos (fun _ => z) ω₃ z := by
  let := (D d).topology
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover _ (D d) z.obj hz
  obtain ⟨m, hm⟩ := hcalc.mapData d hd (oneBlock d hd)
  exact ⟨χ, hcalc.oneBlockProduct.isKPInducedProduct_self hd m hm hz hχ⟩

/-- The central character `ω` of a product of two irreducible factors `x, y` is genuine, and its
value at the lift of `a ^ n I` is the product of the scalar power values of `x` and `y`. -/
theorem pair_scalar (hcalc : KPProductCalculus hn hA K H c D ε) {N a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (h : a + b = N) {x : 𝓡 a} {y : 𝓡 b}
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P : 𝓡 N}
    (hP : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h x y) ω P) :
    (∀ a, ω ⟨inl (𝒢 N) a, (𝒢 N).inl_mem_center a⟩ = ε.val a) ∧
      ∀ z : Fˣ, (ω ⟨scalarPowerLift (𝒢 N) n z, scalarPowerLift_mem_center (𝒢 N) n hA z⟩ : ℂ) =
        kpScalarPowerValue x z * kpScalarPowerValue y z := by
  obtain ⟨m, hm⟩ := hcalc.mapData N (by omega) (BlockShape.ofPair a b ha hb h)
  obtain ⟨hgen, hsc⟩ := hP.blockScalar m hm (by omega)
    (blockPairFamily_isIrreducible ha hb h x y hx hy) hcalc.skew hcalc.radical (hcalc.torus N)
  exact ⟨hgen, fun z => (hsc z).trans (prod_kpBlockScalar_ofPair ha hb h x y z)⟩

/-- A product of two irreducible factors exists at a genuine character with the right scalar
values. -/
theorem exists_pair (hcalc : KPProductCalculus hn hA K H c D ε) {N a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (h : a + b = N) {x : 𝓡 a} {y : 𝓡 b}
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ}
    (hgen : ∀ a, ω ⟨inl (𝒢 N) a, (𝒢 N).inl_mem_center a⟩ = ε.val a)
    (hscalar : ∀ z : Fˣ,
      (ω ⟨scalarPowerLift (𝒢 N) n z, scalarPowerLift_mem_center (𝒢 N) n hA z⟩ : ℂ) =
        kpScalarPowerValue x z * kpScalarPowerValue y z) :
    ∃ P, IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h x y) ω P :=
  hcalc.exists_isKPInducedProduct (by omega) _ _ (blockPairFamily_isIrreducible ha hb h x y hx hy)
    hgen fun z => (hscalar z).trans (prod_kpBlockScalar_ofPair ha hb h x y z).symm

/-- A product of three irreducible factors exists at a genuine character with the right scalar
values. -/
theorem exists_triple (hcalc : KPProductCalculus hn hA K H c D ε) {N a b d : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) (h : a + b + d = N) {x : 𝓡 a} {y : 𝓡 b} {w : 𝓡 d}
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible)
    (hw : letI := (D d).topology; w.obj.IsIrreducible)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ}
    (hgen : ∀ a, ω ⟨inl (𝒢 N) a, (𝒢 N).inl_mem_center a⟩ = ε.val a)
    (hscalar : ∀ z : Fˣ,
      (ω ⟨scalarPowerLift (𝒢 N) n z, scalarPowerLift_mem_center (𝒢 N) n hA z⟩ : ℂ) =
        kpScalarPowerValue x z * kpScalarPowerValue y z * kpScalarPowerValue w z) :
    ∃ P, IsKPInducedProduct hn hA K H c D ε (BlockShape.ofTriple a b d ha hb hd h)
      (Nat.succ_pos 2) (blockTripleFamily (T := fun s => 𝓡 s) ha hb hd h x y w) ω P :=
  hcalc.exists_isKPInducedProduct (by omega) _ _
    (blockTripleFamily_isIrreducible ha hb hd h hx hy hw) hgen
    fun z => (hscalar z).trans (prod_kpBlockScalar_ofTriple ha hb hd h x y w z).symm

/-- The exchange step for two irreducible factors (the induction step in the proof of Lemma A.7
of Lapid and Mínguez, 2016, in the form used by Kaplan, Lapid and Zou for Proposition 7.4).

Let `ρ, Y, π₂` be irreducible of ranks `p, q, t` and let `π₁` be irreducible of rank
`s₁ = p + q`, a subrepresentation of a product `ρ × Y` and a quotient of a product `Y × ρ`
(at any central characters). Let `W` (rank `s₂ = p + t`) be irreducible and a product both of
`(ρ, π₂)` and of `(π₂, ρ)`, and let `X` (rank `s₃ = q + t`) be irreducible and a product both of
`(Y, π₂)` and of `(π₂, Y)`. Let `P₁₂` and `P₂₁` be products of `(π₁, π₂)` and `(π₂, π₁)` at the
same character `ω`, and suppose that the metaplectic tensor products of `(ρ, X)` for `ω` occur
with multiplicity one in the Jacquet modules of their inductions. Then `P₁₂` and `P₂₁` are
irreducible and isomorphic.

Both `P₁₂` and `P₂₁` are subrepresentations of `ρ × X` and quotients of `X × ρ`: induction in
stages identifies `ρ × (Y × π₂)`, `ρ × (π₂ × Y)`, `(ρ × π₂) × Y`, `(π₂ × ρ) × Y`, `Y × (ρ × π₂)`,
`Y × (π₂ × ρ)`, `(Y × π₂) × ρ` and `(π₂ × Y) × ρ` with the corresponding triple products, and
embeds `π₁ × π₂` and `π₂ × π₁` into (or presents them as quotients of) the triple products
through `π₁ ⊂ ρ × Y` and `Y × ρ ↠ π₁`. Corollary 5.5 of Kaplan, Lapid and Zou then shows that
both are irreducible, and the uniqueness of the irreducible subrepresentation of `ρ × X` (from
the same multiplicity one) shows that they are isomorphic. -/
theorem exchange (hcalc : KPProductCalculus hn hA K H c D ε)
    {p q t s₁ s₂ s₃ N : ℕ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t)
    (h₁ : p + q = s₁) (h₁' : q + p = s₁) (h₂ : p + t = s₂) (h₂' : t + p = s₂)
    (h₃ : q + t = s₃) (h₃' : t + q = s₃) (hN : s₁ + t = N) (hN' : t + s₁ = N)
    {ρ : 𝓡 p} {Y : 𝓡 q} {π₂ : 𝓡 t} {π₁ I₁ I₁' : 𝓡 s₁} {W : 𝓡 s₂} {X : 𝓡 s₃}
    (hρ : letI := (D p).topology; ρ.obj.IsIrreducible)
    (hY : letI := (D q).topology; Y.obj.IsIrreducible)
    (hπ₂ : letI := (D t).topology; π₂.obj.IsIrreducible)
    (hπ₁ : letI := (D s₁).topology; π₁.obj.IsIrreducible)
    (hW : letI := (D s₂).topology; W.obj.IsIrreducible)
    (hX : letI := (D s₃).topology; X.obj.IsIrreducible)
    {ω₁ ω₁' : Subgroup.center (𝒢 s₁).Extension →* ℂˣ}
    (hI₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair p q hp hq h₁) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hp hq h₁ ρ Y) ω₁ I₁)
    (hI₁' : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair q p hq hp h₁') Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hq hp h₁' Y ρ) ω₁' I₁')
    (hsub : letI := (D s₁).topology; π₁.obj.IsSubrepresentation I₁.obj)
    (hquot : letI := (D s₁).topology; π₁.obj.IsQuotient I₁'.obj)
    {ωW : Subgroup.center (𝒢 s₂).Extension →* ℂˣ}
    (hW₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair p t hp ht h₂) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hp ht h₂ ρ π₂) ωW W)
    (hW₂ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair t p ht hp h₂') Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ht hp h₂' π₂ ρ) ωW W)
    {ωX : Subgroup.center (𝒢 s₃).Extension →* ℂˣ}
    (hX₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair q t hq ht h₃) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hq ht h₃ Y π₂) ωX X)
    (hX₂ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair t q ht hq h₃') Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ht hq h₃' π₂ Y) ωX X)
    {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P₁₂ P₂₁ : 𝓡 N}
    (hP₁₂ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair s₁ t (by omega) ht hN)
      Nat.zero_lt_two (blockPairFamily (T := fun s => 𝓡 s) (by omega) ht hN π₁ π₂) ω P₁₂)
    (hP₂₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair t s₁ ht (by omega) hN')
      Nat.zero_lt_two (blockPairFamily (T := fun s => 𝓡 s) ht (by omega) hN' π₂ π₁) ω P₂₁)
    (hmult : IsKPProductJacquetMultiplicityOne hn hA K H c D ε
      (BlockShape.ofPair p s₃ hp (by omega) (by omega)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hp (by omega) (by omega) ρ X) ω) :
    (letI := (D N).topology; P₁₂.obj.IsIrreducible) ∧
      (letI := (D N).topology; P₂₁.obj.IsIrreducible) ∧ Nonempty (P₁₂ ≅ P₂₁) := by
  have hs₁ : 0 < s₁ := by omega
  have hs₂ : 0 < s₂ := by omega
  have hs₃ : 0 < s₃ := by omega
  have hR : p + s₃ = N := by omega
  have hR' : s₃ + p = N := by omega
  have hYW : q + s₂ = N := by omega
  have hWY : s₂ + q = N := by omega
  have hN0 : 0 < N := by omega
  -- one-block self products
  obtain ⟨ωρ, hρ₁⟩ := hcalc.exists_oneBlock_self hp hρ
  obtain ⟨ωY, hY₁⟩ := hcalc.exists_oneBlock_self hq hY
  obtain ⟨ωπ, hπ₂₁⟩ := hcalc.exists_oneBlock_self ht hπ₂
  -- scalar values
  obtain ⟨hgen, hω⟩ := hcalc.pair_scalar hs₁ ht hN hπ₁ hπ₂ hP₁₂
  have hπ₁s : ∀ z, kpScalarPowerValue π₁ z = kpScalarPowerValue ρ z * kpScalarPowerValue Y z :=
    fun z => (hI₁.kpScalarPowerValue_of_isSubrepresentation hπ₁ hsub z).trans
      ((hcalc.pair_scalar hp hq h₁ hρ hY hI₁).2 z)
  have hWs : ∀ z, kpScalarPowerValue W z = kpScalarPowerValue ρ z * kpScalarPowerValue π₂ z :=
    fun z => (hW₁.kpScalarPowerValue_of_isSubrepresentation hW
      (SmoothRep.isSubrepresentation_self _) z).trans ((hcalc.pair_scalar hp ht h₂ hρ hπ₂ hW₁).2 z)
  have hXs : ∀ z, kpScalarPowerValue X z = kpScalarPowerValue Y z * kpScalarPowerValue π₂ z :=
    fun z => (hX₁.kpScalarPowerValue_of_isSubrepresentation hX
      (SmoothRep.isSubrepresentation_self _) z).trans ((hcalc.pair_scalar hq ht h₃ hY hπ₂ hX₁).2 z)
  -- the products at `ω`
  obtain ⟨Q₁, hQ₁⟩ := hcalc.exists_triple hp hq ht (by omega) hρ hY hπ₂ hgen
    fun z => by rw [hω, hπ₁s]
  obtain ⟨Q₂, hQ₂⟩ := hcalc.exists_triple hq hp ht (by omega) hY hρ hπ₂ hgen
    fun z => by rw [hω, hπ₁s]; ring
  obtain ⟨Q₃, hQ₃⟩ := hcalc.exists_triple hq ht hp (by omega) hY hπ₂ hρ hgen
    fun z => by rw [hω, hπ₁s]; ring
  obtain ⟨Q₄, hQ₄⟩ := hcalc.exists_triple ht hp hq (by omega) hπ₂ hρ hY hgen
    fun z => by rw [hω, hπ₁s]; ring
  obtain ⟨Q₅, hQ₅⟩ := hcalc.exists_triple hp ht hq (by omega) hρ hπ₂ hY hgen
    fun z => by rw [hω, hπ₁s]; ring
  obtain ⟨Q₆, hQ₆⟩ := hcalc.exists_triple ht hq hp (by omega) hπ₂ hY hρ hgen
    fun z => by rw [hω, hπ₁s]; ring
  obtain ⟨R, hRp⟩ := hcalc.exists_pair hp hs₃ hR hρ hX hgen
    fun z => by rw [hω, hπ₁s, hXs]; ring
  obtain ⟨R', hR'p⟩ := hcalc.exists_pair hs₃ hp hR' hX hρ hgen
    fun z => by rw [hω, hπ₁s, hXs]; ring
  obtain ⟨YW, hYWp⟩ := hcalc.exists_pair hq hs₂ hYW hY hW hgen
    fun z => by rw [hω, hπ₁s, hWs]; ring
  obtain ⟨WY, hWYp⟩ := hcalc.exists_pair hs₂ hq hWY hW hY hgen
    fun z => by rw [hω, hπ₁s, hWs]; ring
  -- the twelve applications of induction in stages
  have c₁ := (hcalc.assoc.leftTriple hp hq ht h₁ hN hρ hY hπ₂ hπ₁ hI₁ hπ₂₁ hP₁₂ hQ₁).1 hsub
  obtain ⟨e₂⟩ := (hcalc.assoc.rightTriple hp hq ht h₃ hR hρ hY hπ₂ hX hρ₁ hX₁ hRp hQ₁).2.2
    ⟨Iso.refl X⟩
  have c₃ := (hcalc.assoc.leftTriple hq hp ht h₁' hN hY hρ hπ₂ hπ₁ hI₁' hπ₂₁ hP₁₂ hQ₂).2.1 hquot
  obtain ⟨e₄⟩ := (hcalc.assoc.rightTriple hq hp ht h₂ hYW hY hρ hπ₂ hW hY₁ hW₁ hYWp hQ₂).2.2
    ⟨Iso.refl W⟩
  obtain ⟨e₅⟩ := (hcalc.assoc.rightTriple hq ht hp h₂' hYW hY hπ₂ hρ hW hY₁ hW₂ hYWp hQ₃).2.2
    ⟨Iso.refl W⟩
  obtain ⟨e₆⟩ := (hcalc.assoc.leftTriple hq ht hp h₃ hR' hY hπ₂ hρ hX hX₁ hρ₁ hR'p hQ₃).2.2
    ⟨Iso.refl X⟩
  have c₇ := (hcalc.assoc.rightTriple ht hp hq h₁ hN' hπ₂ hρ hY hπ₁ hπ₂₁ hI₁ hP₂₁ hQ₄).1 hsub
  obtain ⟨e₈⟩ := (hcalc.assoc.leftTriple ht hp hq h₂' hWY hπ₂ hρ hY hW hW₂ hY₁ hWYp hQ₄).2.2
    ⟨Iso.refl W⟩
  obtain ⟨e₉⟩ := (hcalc.assoc.leftTriple hp ht hq h₂ hWY hρ hπ₂ hY hW hW₁ hY₁ hWYp hQ₅).2.2
    ⟨Iso.refl W⟩
  obtain ⟨e₁₀⟩ := (hcalc.assoc.rightTriple hp ht hq h₃' hR hρ hπ₂ hY hX hρ₁ hX₂ hRp hQ₅).2.2
    ⟨Iso.refl X⟩
  have c₁₁ := (hcalc.assoc.rightTriple ht hq hp h₁' hN' hπ₂ hY hρ hπ₁ hπ₂₁ hI₁' hP₂₁ hQ₆).2.1
    hquot
  obtain ⟨e₁₂⟩ := (hcalc.assoc.leftTriple ht hq hp h₃' hR' hπ₂ hY hρ hX hX₂ hρ₁ hR'p hQ₆).2.2
    ⟨Iso.refl X⟩
  let := (D N).topology
  have hsub₁₂ : P₁₂.obj.IsSubrepresentation R.obj :=
    c₁.trans_iso ((ObjectProperty.ι _).mapIso e₂.symm)
  have hquot₁₂ : P₁₂.obj.IsQuotient R'.obj :=
    c₃.trans_iso ((ObjectProperty.ι _).mapIso (e₄.symm ≪≫ e₅ ≪≫ e₆.symm))
  have hsub₂₁ : P₂₁.obj.IsSubrepresentation R.obj :=
    c₇.trans_iso ((ObjectProperty.ι _).mapIso (e₈.symm ≪≫ e₉ ≪≫ e₁₀.symm))
  have hquot₂₁ : P₂₁.obj.IsQuotient R'.obj :=
    c₁₁.trans_iso ((ObjectProperty.ι _).mapIso e₁₂.symm)
  -- irreducibility by Corollary 5.5
  have hirr₁₂ : P₁₂.obj.IsIrreducible :=
    hcalc.criterion.pair hp hs₃ hR hR' hρ hX hRp hR'p hmult (hP₁₂.nontrivial hN0)
      hP₁₂.hasFiniteLength hsub₁₂ hquot₁₂
  have hirr₂₁ : P₂₁.obj.IsIrreducible :=
    hcalc.criterion.pair hp hs₃ hR hR' hρ hX hRp hR'p hmult (hP₂₁.nontrivial hN0)
      hP₂₁.hasFiniteLength hsub₂₁ hquot₂₁
  -- the isomorphism from the uniqueness of the irreducible subrepresentation of `ρ × X`
  obtain ⟨m, τ, hτ, ⟨eR⟩⟩ := hRp
  obtain ⟨S, -, -, huniq, -⟩ := kpNormalizedInduction_socle_of_jacquetMultiplicityOne _ (D N)
    hn ε _ τ hτ.1 (hmult m τ hτ)
  obtain ⟨f₁⟩ := huniq P₁₂.obj hirr₁₂ (hsub₁₂.trans_iso ((ObjectProperty.ι _).mapIso eR.symm))
  obtain ⟨f₂⟩ := huniq P₂₁.obj hirr₂₁ (hsub₂₁.trans_iso ((ObjectProperty.ι _).mapIso eR.symm))
  exact ⟨hirr₁₂, hirr₂₁, ⟨ObjectProperty.isoMk _ (f₁ ≪≫ f₂.symm)⟩⟩

end KPProductCalculus

end Scalars

end Langlands.KazhdanPatterson
