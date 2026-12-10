import Langlands.Covering.KazhdanPatterson.KPTwoSegmentProductStatement
import Langlands.Covering.KazhdanPatterson.KPTwoSegmentSocleProductFormulas
import Langlands.Covering.KazhdanPatterson.KPTwoSegmentHeadProductFormulas
import Langlands.Covering.KazhdanPatterson.KPUnlinkedProductIrreducibilityProof

/-! # The two-segment product formulas -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (BlockShape)
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

section PairFormula

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

set_option hygiene false in
local notation "𝒢" r:max => (K r).pointwiseMul (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" r:max => KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε

set_option hygiene false in
local notation "Char" r:max => Subgroup.center (𝒢 r).Extension →* ℂˣ

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

set_option hygiene false in
local notation "Pair" => IsKPPairProduct (hn := hn) (hA := hA) (K := K)
  (H := H) (c := c) (D := D) (ε := ε)

omit [NeZero n] in
/-- A formula for every realization of the ordered product applies to the induction
of each supplied tensor product. -/
private theorem overlapFormula_of_pairFormula
    {N : ℕ} (ω : Char N) (J U : Seg)
    (M : ∀ E : Seg, Char E.val.degree → 𝓡 E.val.degree → Prop)
    (R : 𝓡 N → Prop)
    (hPair : ∃ h : J.val.degree + U.val.degree = N,
      ∀ {ωJ : Char J.val.degree} {ωU : Char U.val.degree}
        {X : 𝓡 J.val.degree} {Y : 𝓡 U.val.degree},
        M J ωJ X → M U ωU Y →
        ∀ W : 𝓡 N, Pair J.val.degree_pos U.val.degree_pos h X Y ω W → R W) :
    ∃ h : J.val.degree + U.val.degree = N,
      let B := BlockShape.ofPair _ _ J.val.degree_pos U.val.degree_pos h
      ∀ (ωJ : Char J.val.degree) (ωU : Char U.val.degree)
        (X : 𝓡 J.val.degree) (Y : 𝓡 U.val.degree),
        M J ωJ X → M U ωU Y →
        ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
            (𝒢 N) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
          (τ : letI := (D N).topology
            GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B (𝒢 N)) ε),
          IsGenuineMetaplecticTensorProduct B n (𝒢 N) hn (D N) ε (fun i => K (B.size i)) H c m
            hA (fun i => D (B.size i)) Nat.zero_lt_two
            (blockPairFamily (T := fun s => 𝓡 s) J.val.degree_pos U.val.degree_pos h X Y) ω τ →
          R ((kpNormalizedInduction (𝒢 N) (D N) hn ε B).obj τ) := by
  obtain ⟨h, hf⟩ := hPair
  refine ⟨h, ?_⟩
  dsimp only
  intro ωJ ωU X Y hX hY m τ hτ
  let B : BlockShape N := BlockShape.ofPair _ _ J.val.degree_pos U.val.degree_pos h
  change KPGenuineLeviSmoothRep.{u, u} (𝒢 N) (D N).topology ε B at τ
  let W := (kpNormalizedInduction (𝒢 N) (D N) hn ε B).obj τ
  have hW : Pair J.val.degree_pos U.val.degree_pos h X Y ω W :=
    IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct
      (K := K) (B := B) (D := D) (m := m) (τ := τ) hτ
  exact hf (ωJ := ωJ) (ωU := ωU) (X := X) (Y := Y) hX hY W hW

omit [NeZero n] in
/-- The two-segment conclusions expressed for an arbitrary realization of each product. -/
private def pairFormulas
    (A B : Seg) (ω : Char (A.val.degree + B.val.degree))
    (M : ∀ E : Seg, Char E.val.degree → 𝓡 E.val.degree → Prop)
    (R : 𝓡 (A.val.degree + B.val.degree) → 𝓡 (A.val.degree + B.val.degree) → Prop) : Prop :=
    let N := A.val.degree + B.val.degree
    ∀ {ωA : Char A.val.degree} {ωB : Char B.val.degree}
        {X : 𝓡 A.val.degree} {Y : 𝓡 B.val.degree},
      M A ωA X → M B ωB Y →
      ∀ {P : 𝓡 N}, Pair A.val.degree_pos B.val.degree_pos rfl X Y ω P →
        (A.IsWeaklyLinked B → (letI := (D N).topology; repLength P.obj.representation = 2)) ∧
        (¬ A.IsWeaklyLinked B → (letI := (D N).topology; P.obj.IsIrreducible)) ∧
        ∀ {E U : Seg}, A.IsWeaklyEquivalent E → E.Precedes B →
          U.val.support = E.val.support ∪ B.val.support →
          (∀ J : Seg, J.val.support = E.val.support ∩ B.val.support →
            ∃ h : J.val.degree + U.val.degree = N,
              ∀ {ωJ : Char J.val.degree} {ωU : Char U.val.degree}
                {XJ : 𝓡 J.val.degree} {XU : 𝓡 U.val.degree},
                M J ωJ XJ → M U ωU XU →
                ∀ W : 𝓡 N, Pair J.val.degree_pos U.val.degree_pos h XJ XU ω W → R P W) ∧
          (E.val.support ∩ B.val.support = ∅ →
            ∃ h : U.val.degree = N, ∀ XU : 𝓡 U.val.degree,
              M U (Eq.ndrec (motive := fun s => Char s) ω h.symm) XU →
              R P (Eq.ndrec (motive := fun s => 𝓡 s) XU h))

omit [NeZero n] in
/-- The two-segment conclusions expressed for given inducing tensors. -/
private abbrev tensorFormulas
    (A B : Seg) (ω : Char (A.val.degree + B.val.degree))
    (M : ∀ E : Seg, Char E.val.degree → 𝓡 E.val.degree → Prop)
    (R : 𝓡 (A.val.degree + B.val.degree) → 𝓡 (A.val.degree + B.val.degree) → Prop) : Prop :=
    let N := A.val.degree + B.val.degree
    let Shape : ∀ {a b : ℕ}, 0 < a → 0 < b → a + b = N → BlockShape N :=
      fun {a b} ha hb h => BlockShape.ofPair a b ha hb h
    let Map : BlockShape N → Type u := fun C =>
      NormalizedTwoCocycle.MapData (blockLeviCocycle C (fun i => K (C.size i)) H c)
        (𝒢 N) (MonoidHom.id (rootsOfUnity n F)) (C.leviEmbedding F)
    let Levi : BlockShape N → Type (u + 1) := fun C =>
      letI := (D N).topology
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion C (𝒢 N)) ε
    let Tensor : ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N),
        𝓡 a → 𝓡 b → Map (Shape ha hb h) → Levi (Shape ha hb h) → Prop :=
      fun {_a _b} ha hb h X Y m τ =>
        IsGenuineMetaplecticTensorProduct (Shape ha hb h) n (𝒢 N) hn (D N) ε
          (fun i => K ((Shape ha hb h).size i)) H c m hA
          (fun i => D ((Shape ha hb h).size i)) Nat.zero_lt_two
          (blockPairFamily (T := fun s => 𝓡 s) ha hb h X Y) ω τ
    let Ind : ∀ C, Levi C → 𝓡 N := fun C τ =>
      (kpNormalizedInduction (𝒢 N) (D N) hn ε C).obj τ
    let C₀ := Shape A.val.degree_pos B.val.degree_pos rfl
    ∀ (ωA : Char A.val.degree) (ωB : Char B.val.degree)
        (X : 𝓡 A.val.degree) (Y : 𝓡 B.val.degree),
      M A ωA X → M B ωB Y →
      ∀ (m : Map C₀) (τ : Levi C₀), Tensor A.val.degree_pos B.val.degree_pos rfl X Y m τ →
        let P := Ind C₀ τ
        (A.IsWeaklyLinked B → (letI := (D N).topology; repLength P.obj.representation = 2)) ∧
        (¬ A.IsWeaklyLinked B → (letI := (D N).topology; P.obj.IsIrreducible)) ∧
        ∀ E : Seg, A.IsWeaklyEquivalent E → E.Precedes B →
          ∀ U : Seg, U.val.support = E.val.support ∪ B.val.support →
            (∀ J : Seg, J.val.support = E.val.support ∩ B.val.support →
              ∃ h : J.val.degree + U.val.degree = N,
                ∀ (ωJ : Char J.val.degree) (ωU : Char U.val.degree)
                    (XJ : 𝓡 J.val.degree) (XU : 𝓡 U.val.degree),
                  M J ωJ XJ → M U ωU XU →
                  ∀ (m' : Map (Shape J.val.degree_pos U.val.degree_pos h))
                    (τ' : Levi (Shape J.val.degree_pos U.val.degree_pos h)),
                    Tensor J.val.degree_pos U.val.degree_pos h XJ XU m' τ' →
                    R P (Ind (Shape J.val.degree_pos U.val.degree_pos h) τ')) ∧
            (E.val.support ∩ B.val.support = ∅ →
              ∃ h : U.val.degree = N, ∀ XU : 𝓡 U.val.degree,
                M U (Eq.ndrec (motive := fun s => Char s) ω h.symm) XU →
                R P (Eq.ndrec (motive := fun s => 𝓡 s) XU h))

set_option maxHeartbeats 18000 in
set_option maxRecDepth 128 in
omit [NeZero n] in
/-- Specialize an ordered pair product formula to products presented by their inducing tensors. -/
private theorem tensorFormulas_of_pairFormulas
    (A B : Seg) (ω : Char (A.val.degree + B.val.degree))
    (M : ∀ E : Seg, Char E.val.degree → 𝓡 E.val.degree → Prop)
    (R : 𝓡 (A.val.degree + B.val.degree) → 𝓡 (A.val.degree + B.val.degree) → Prop)
    (hPair : pairFormulas A B ω M R) : tensorFormulas A B ω M R := by
  refine fun ωA ωB X Y hX hY m τ hτ => ?_
  let N := A.val.degree + B.val.degree
  let C : BlockShape N := BlockShape.ofPair _ _ A.val.degree_pos B.val.degree_pos rfl
  change KPGenuineLeviSmoothRep.{u, u} (𝒢 N) (D N).topology ε C at τ
  let P := (kpNormalizedInduction (𝒢 N) (D N) hn ε C).obj τ
  have hP : Pair A.val.degree_pos B.val.degree_pos rfl X Y ω P :=
    IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct
      (K := K) (B := C) (D := D) (m := m) (τ := τ) hτ
  have hF := hPair (ωA := ωA) (ωB := ωB) (X := X) (Y := Y) hX hY (P := P) hP
  refine ⟨?_, ?_, ?_⟩
  · intro hlink
    with_reducible_and_instances exact hF.1 hlink
  · intro hlink
    with_reducible_and_instances exact hF.2.1 hlink
  · intro E hw hpre U hU
    have hLinked := hF.2.2 (E := E) (U := U) hw hpre hU
    constructor
    · intro J hJ
      have h := overlapFormula_of_pairFormula ω J U M (R P) (hLinked.1 J hJ)
      with_reducible_and_instances exact h
    · with_reducible_and_instances exact hLinked.2

omit [NeZero n] in
private theorem tensorFormulasFor
    (hZ : KPTwoSegmentSocleProductFormulasFor hn hA K H c D ε)
    (hL : KPTwoSegmentHeadProductFormulasFor hn hA K H c D ε)
    (A B : Seg) (ω : Char (A.val.degree + B.val.degree)) :
    letI := (D (A.val.degree + B.val.degree)).topology
    tensorFormulas A B ω (fun E => IsKPSegmentSocle hn hA K H c D ε E.val)
      (fun P W => IsIrreducibleSocle P.obj.representation W.obj.representation) ∧
    tensorFormulas A B ω (fun E => IsKPSegmentHead hn hA K H c D ε E.val)
      (fun P W => IsIrreducibleHead P.obj.representation W.obj.representation) := by
  let _ : TopologicalSpace (𝒢 (A.val.degree + B.val.degree)).Extension :=
    (D (A.val.degree + B.val.degree)).topology
  constructor
  · have hPair : pairFormulas A B ω (fun E => IsKPSegmentSocle hn hA K H c D ε E.val)
        (fun P W => IsIrreducibleSocle P.obj.representation W.obj.representation) := by
      delta pairFormulas
      refine fun {ωA ωB X Y} hX hY {P} hP => ?_
      have h := hZ A B (ωA := ωA) (ωB := ωB) (ZA := X) (ZB := Y)
        hX hY (ω := ω) (P := P) hP
      with_reducible_and_instances exact h
    have h := tensorFormulas_of_pairFormulas (hn := hn) (hA := hA) (K := K)
      (H := H) (c := c) (D := D) (ε := ε) A B ω
      (fun E => IsKPSegmentSocle hn hA K H c D ε E.val)
      (fun P W => IsIrreducibleSocle P.obj.representation W.obj.representation) hPair
    with_reducible_and_instances exact h
  · have hPair : pairFormulas A B ω (fun E => IsKPSegmentHead hn hA K H c D ε E.val)
        (fun P W => IsIrreducibleHead P.obj.representation W.obj.representation) := by
      delta pairFormulas
      refine fun {ωA ωB X Y} hX hY {P} hP => ?_
      have h := hL A B (ωA := ωA) (ωB := ωB) (LA := X) (LB := Y)
        hX hY (ω := ω) (P := P) hP
      with_reducible_and_instances exact h
    have h := tensorFormulas_of_pairFormulas (hn := hn) (hA := hA) (K := K)
      (H := H) (c := c) (D := D) (ε := ε) A B ω
      (fun E => IsKPSegmentHead hn hA K H c D ε E.val)
      (fun P W => IsIrreducibleHead P.obj.representation W.obj.representation) hPair
    with_reducible_and_instances exact h

end PairFormula

set_option maxHeartbeats 20000 in
set_option maxRecDepth 256 in
/-- The irreducibility, length, socle and cosocle formulas for products of two
genuine segment representations (Kaplan–Lapid–Zou, Proposition 7.4). -/
theorem kpTwoSegmentProduct : KPTwoSegmentProductStatement.{u} := by
  refine fun F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ D ε A B ω => ?_
  let K := fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
  have hZ : KPTwoSegmentSocleProductFormulasFor hn hA K H c D ε :=
    kpTwoSegmentSocleProductFormulas hζ H hH hn hA c hc ψ hψ D ε
  have hL : KPTwoSegmentHeadProductFormulasFor hn hA K H c D ε :=
    kpTwoSegmentHeadProductFormulasFor hζ H hH hn hA c hc ψ hψ D ε
      (kpHeadSingletonBase hζ H hH hn hA c hc ψ hψ D)
  have h := tensorFormulasFor (hn := hn) (hA := hA) (K := K)
    (H := H) (c := c) (D := D) (ε := ε) hZ hL A B ω
  with_reducible_and_instances exact h

end Langlands.KazhdanPatterson
