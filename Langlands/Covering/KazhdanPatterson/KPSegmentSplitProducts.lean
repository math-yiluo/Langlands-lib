import Langlands.Covering.KazhdanPatterson.KPProductExchangeStep
import Langlands.Covering.KazhdanPatterson.KPSegmentReversedEmbedding
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCoarseCompatibility
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleHeadProof

/-! # Segment representations inside products of their subsegment representations

For `0 < q < b - a + 1`, a representation `Z([a, b]_ρ)_ω` is a subrepresentation of a product
`(Z([a, a + q - 1]_ρ) × Z([a + q, b]_ρ))_ω` at the same central character `ω`, and, under the
decreasing-product cosocle property, a quotient of a product
`(Z([a + q, b]_ρ) × Z([a, a + q - 1]_ρ))_ω`. The products exist because the scalar by which the
lift of `a ^ n I` acts on `Z(Δ)` is the product of the scalars of the members, and this product
splits along the subsegments. `KPSegmentSocleReversedHeadFor` records, for a general family of
covers, the part of Kaplan, Lapid and Zou, Proposition 7.2, that makes every `Z(Δ)_ω` a
decreasing-product cosocle; `kpSegmentSocleReversedHeadFor` proves it for the Kazhdan–Patterson
covers. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

section Generic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

variable (hn hA K H c D ε) in
/-- Every representation `Z(Δ)_ω` of a segment `Δ = [a, b]_ρ` whose base `ρ` is irreducible and
quasicuspidal and whose real number `s` is the reducibility exponent of `ρ` satisfies the
decreasing-product cosocle property `IsKPSegmentReversedHead`: it is also the irreducible
cosocle of a decreasing product `(ρν_ρ^b × ⋯ × ρν_ρ^a)_ω`. For the Kazhdan–Patterson covers this
is part of Kaplan, Lapid and Zou, Proposition 7.2 (`kpSegmentSocleReversedHeadFor`). -/
def KPSegmentSocleReversedHeadFor : Prop :=
  ∀ (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε),
    (letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible) →
    (letI := (D Δ.rank).topology;
      IsKPQuasicuspidal ((K Δ.rank).pointwiseMul (determinantTwist H c)) (D Δ.rank) hn
        Δ.base.obj.representation) →
    IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base Δ.exponent →
    ∀ (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
      (Z : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
        (D Δ.degree).topology ε),
      IsKPSegmentSocle hn hA K H c D ε Δ ω Z → IsKPSegmentReversedHead hn hA K H c D ε Δ ω Z

omit [NeZero n] in
/-- The product over the members of `[a, b]_ρ` of their block scalars is the product of the
corresponding products for `[a, a + q - 1]_ρ` and `[a + q, b]_ρ`. -/
theorem KPSegment.prod_kpBlockScalar_initial_terminal
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length) (a : Fˣ) :
    ∏ i, kpBlockScalar Δ.shape Δ.factors a i =
      (∏ i, kpBlockScalar (Δ.initial q hq).shape (Δ.initial q hq).factors a i) *
      ∏ i, kpBlockScalar (Δ.terminal q hqm).shape (Δ.terminal q hqm).factors a i := by
  let g : ℕ → ℂ := fun k => kpScalarPowerValue (Δ.member k) a
  have e₀ : ∏ i, kpBlockScalar Δ.shape Δ.factors a i = ∏ i : Fin Δ.length, g i := rfl
  have e₁ : ∏ i, kpBlockScalar (Δ.initial q hq).shape (Δ.initial q hq).factors a i =
      ∏ i : Fin q, g i := rfl
  have e₂ : ∏ i, kpBlockScalar (Δ.terminal q hqm).shape (Δ.terminal q hqm).factors a i =
      ∏ i : Fin (Δ.length - q), g (q + i) :=
    Finset.prod_congr rfl fun i _ =>
      congrArg (fun X => kpScalarPowerValue X a) (Δ.terminal_member q hqm i)
  rw [e₀, e₁, e₂, Fin.prod_univ_eq_prod_range g, Fin.prod_univ_eq_prod_range g,
    Fin.prod_univ_eq_prod_range (fun i => g (q + i)), ← Finset.prod_range_add,
    Nat.add_sub_cancel' hqm.le]

/-- The central character `ω` of a representation `Z(Δ)_ω` of a segment with an irreducible
base is genuine, and at the lift of `a ^ n I` it takes the product over the members of their
block scalars. -/
theorem KPProductCalculus.segmentSocle_scalar (hcalc : KPProductCalculus hn hA K H c D ε)
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hb : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    {ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z) :
    (∀ a, ω ⟨inl ((K Δ.degree).pointwiseMul (determinantTwist H c)) a,
        ((K Δ.degree).pointwiseMul (determinantTwist H c)).inl_mem_center a⟩ = ε.val a) ∧
      ∀ a : Fˣ, (ω ⟨scalarPowerLift ((K Δ.degree).pointwiseMul (determinantTwist H c)) n a,
          scalarPowerLift_mem_center ((K Δ.degree).pointwiseMul (determinantTwist H c)) n hA a⟩ :
          ℂ) = ∏ i, kpBlockScalar Δ.shape Δ.factors a i :=
  (IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct hZ.choose_spec.choose_spec.1).blockScalar
    (hcalc.mapData Δ.degree Δ.degree_pos Δ.shape).choose
    (hcalc.mapData Δ.degree Δ.degree_pos Δ.shape).choose_spec Δ.degree_pos
    (fun i => KPSegment.member_isIrreducible Δ i hb) hcalc.skew hcalc.radical
    (hcalc.torus Δ.degree)

/-- The scalar by which the lift of `a ^ n I` acts on a representation `Z(Δ)_ω` of a segment
with an irreducible base is the product over the members of their block scalars. -/
theorem KPProductCalculus.kpScalarPowerValue_segmentSocle (hcalc : KPProductCalculus hn hA K H c D ε)
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hb : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    {ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z) (a : Fˣ) :
    kpScalarPowerValue Z a = ∏ i, kpBlockScalar Δ.shape Δ.factors a i :=
  KPSegment.kpScalarPowerValue_of_socle Δ hb
    (hcalc.mapData Δ.degree Δ.degree_pos Δ.shape).choose
    (hcalc.mapData Δ.degree Δ.degree_pos Δ.shape).choose_spec hcalc.skew hcalc.radical
    (hcalc.torus Δ.degree) ω Z hZ a

omit [NeZero n] in
/-- A representation `Z(Δ)_ω` is irreducible. -/
theorem IsKPSegmentSocle.isIrreducible
    {Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε}
    {ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z) :
    letI := (D Δ.degree).topology; Z.obj.IsIrreducible :=
  hZ.choose_spec.choose_spec.2.1

/-- Let `Δ = [a, b]_ρ` be a segment with an irreducible quasicuspidal base and `0 < q < b - a + 1`.
A representation `Z(Δ)_ω` is a subrepresentation of a product
`(Z([a, a + q - 1]_ρ) × Z([a + q, b]_ρ))_ω` at the same character `ω`, for any representations
`Z([a, a + q - 1]_ρ)` and `Z([a + q, b]_ρ)` (at any central characters). -/
theorem KPProductCalculus.exists_initialSplit_product (hcalc : KPProductCalculus hn hA K H c D ε)
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hb : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hqc : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal ((K Δ.rank).pointwiseMul (determinantTwist H c)) (D Δ.rank) hn
        Δ.base.obj.representation)
    (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)
    {ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ωI : Subgroup.center
      ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ωT : Subgroup.center
      ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε}
    {ZI : KPGenuineSmoothRep.{u, u}
      ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.initial q hq).degree).topology ε}
    {ZT : KPGenuineSmoothRep.{u, u}
      ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.terminal q hqm).degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z)
    (hZI : IsKPSegmentSocle hn hA K H c D ε (Δ.initial q hq) ωI ZI)
    (hZT : IsKPSegmentSocle hn hA K H c D ε (Δ.terminal q hqm) ωT ZT) :
    ∃ I : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
        (D Δ.degree).topology ε,
      IsKPInducedProduct hn hA K H c D ε
        (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
          (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
          (Δ.initial_degree_add_terminal_degree q hq hqm)) Nat.zero_lt_two
        (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
            ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
          (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
          (Δ.initial_degree_add_terminal_degree q hq hqm) ZI ZT) ω I ∧
        (letI := (D Δ.degree).topology; Z.obj.IsSubrepresentation I.obj) := by
  have hsc := hcalc.segmentSocle_scalar Δ hb hZ
  have hI := hcalc.exists_pair (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
    (Δ.initial_degree_add_terminal_degree q hq hqm) hZI.isIrreducible hZT.isIrreducible hsc.1
    (fun z => by
      rw [hcalc.kpScalarPowerValue_segmentSocle (Δ.initial q hq) hb hZI z,
        hcalc.kpScalarPowerValue_segmentSocle (Δ.terminal q hqm) hb hZT z,
        ← Δ.prod_kpBlockScalar_initial_terminal q hq hqm z]
      exact hsc.2 z)
  have hτ := hI.choose_spec.choose_spec.choose_spec.1
  exact ⟨_, IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct hτ,
    Δ.isSubrepresentation_initialSplit_of_isKPSegmentSocle hcalc.assoc hb hqc q hq hqm ω ωI ωT
      Z ZI ZT hZ hZI hZT _ _ hτ⟩

/-- Let `Δ = [a, b]_ρ` be a segment with an irreducible quasicuspidal base and `0 < q < b - a + 1`.
A representation `Z(Δ)_ω` with the decreasing-product cosocle property is a quotient of a
product `(Z([a + q, b]_ρ) × Z([a, a + q - 1]_ρ))_ω` at the same character `ω`, for any
representations `Z([a + q, b]_ρ)` and `Z([a, a + q - 1]_ρ)` with that property. -/
theorem KPProductCalculus.exists_terminalSplit_product (hcalc : KPProductCalculus hn hA K H c D ε)
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hb : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hqc : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal ((K Δ.rank).pointwiseMul (determinantTwist H c)) (D Δ.rank) hn
        Δ.base.obj.representation)
    (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)
    {ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ωI : Subgroup.center
      ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ωT : Subgroup.center
      ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε}
    {ZI : KPGenuineSmoothRep.{u, u}
      ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.initial q hq).degree).topology ε}
    {ZT : KPGenuineSmoothRep.{u, u}
      ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.terminal q hqm).degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z)
    (hZI : IsKPSegmentSocle hn hA K H c D ε (Δ.initial q hq) ωI ZI)
    (hZT : IsKPSegmentSocle hn hA K H c D ε (Δ.terminal q hqm) ωT ZT)
    (hZr : IsKPSegmentReversedHead hn hA K H c D ε Δ ω Z)
    (hZIr : IsKPSegmentReversedHead hn hA K H c D ε (Δ.initial q hq) ωI ZI)
    (hZTr : IsKPSegmentReversedHead hn hA K H c D ε (Δ.terminal q hqm) ωT ZT) :
    ∃ I : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
        (D Δ.degree).topology ε,
      IsKPInducedProduct hn hA K H c D ε
        (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
          (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
          ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)))
        Nat.zero_lt_two
        (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
            ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
          (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
          ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)) ZT ZI) ω I ∧
        (letI := (D Δ.degree).topology; Z.obj.IsQuotient I.obj) := by
  have hsc := hcalc.segmentSocle_scalar Δ hb hZ
  have hI := hcalc.exists_pair (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
    ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))
    hZT.isIrreducible hZI.isIrreducible hsc.1
    (fun z => by
      rw [hcalc.kpScalarPowerValue_segmentSocle (Δ.initial q hq) hb hZI z,
        hcalc.kpScalarPowerValue_segmentSocle (Δ.terminal q hqm) hb hZT z, mul_comm,
        ← Δ.prod_kpBlockScalar_initial_terminal q hq hqm z]
      exact hsc.2 z)
  have hτ := hI.choose_spec.choose_spec.choose_spec.1
  exact ⟨_, IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct hτ,
    Δ.isQuotient_terminalSplit_of_isKPSegmentReversedHead hcalc.assoc hb hqc q hq hqm ω ωT ωI
      Z ZT ZI hZr hZTr hZIr _ _ hτ⟩

/-- Under `KPSegmentSocleReversedHeadFor`, a representation `Z(Δ)_ω` of a segment
`Δ = [a, b]_ρ` with an irreducible quasicuspidal base and its reducibility exponent is a quotient
of a product `(Z([a + q, b]_ρ) × Z([a, a + q - 1]_ρ))_ω` at the same character `ω`, for any
representations `Z([a + q, b]_ρ)` and `Z([a, a + q - 1]_ρ)`. -/
theorem KPProductCalculus.exists_terminalSplit_product_of_socle
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hb : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hqc : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal ((K Δ.rank).pointwiseMul (determinantTwist H c)) (D Δ.rank) hn
        Δ.base.obj.representation)
    (he : IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base Δ.exponent)
    (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)
    {ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ωI : Subgroup.center
      ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ωT : Subgroup.center
      ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε}
    {ZI : KPGenuineSmoothRep.{u, u}
      ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.initial q hq).degree).topology ε}
    {ZT : KPGenuineSmoothRep.{u, u}
      ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.terminal q hqm).degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z)
    (hZI : IsKPSegmentSocle hn hA K H c D ε (Δ.initial q hq) ωI ZI)
    (hZT : IsKPSegmentSocle hn hA K H c D ε (Δ.terminal q hqm) ωT ZT) :
    ∃ I : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
        (D Δ.degree).topology ε,
      IsKPInducedProduct hn hA K H c D ε
        (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
          (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
          ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)))
        Nat.zero_lt_two
        (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
            ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
          (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
          ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)) ZT ZI) ω I ∧
        (letI := (D Δ.degree).topology; Z.obj.IsQuotient I.obj) :=
  hcalc.exists_terminalSplit_product Δ hb hqc q hq hqm hZ hZI hZT (hrev Δ hb hqc he ω Z hZ)
    (hrev (Δ.initial q hq) hb hqc he ωI ZI hZI) (hrev (Δ.terminal q hqm) hb hqc he ωT ZT hZT)

end Generic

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
/-- For the Kazhdan–Patterson covers, every `Z(Δ)_ω` of a segment with an irreducible
quasicuspidal base and its reducibility exponent is a decreasing-product cosocle, by Kaplan,
Lapid and Zou, Proposition 7.2 (`kpSegmentSocleHead`). -/
theorem kpSegmentSocleReversedHeadFor :
    KPSegmentSocleReversedHeadFor hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε :=
  fun Δ hb hq he ω Z hZ =>
    IsKPSegmentSocle.isKPSegmentReversedHead hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead Δ hb
      hq he ω Z hZ

end Family

end Langlands.KazhdanPatterson
