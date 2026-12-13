import Langlands.Covering.KazhdanPatterson.KPDualWordOrder
import Langlands.Covering.KazhdanPatterson.KPMultisegmentClassificationProof
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleHeadProof
import Langlands.Representation.Classification.SegmentHeadProductShiftedSupport
import Langlands.Representation.Classification.BernsteinOrderZeroPositivity
import Langlands.Representation.Filtration.LengthCriterionProof

/-! # Induction on the other constituents of products of segment heads -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

universe u

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
    (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "Order" r => KPMultisegmentOrdering hn hA K H c D ε r
local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

/-- A sorted ordering and an actual product presenting the given Langlands head. -/
def KPMultisegmentOrdering.PresentsHead (a : Fˣ) {r : ℕ} (d : Order r)
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (P X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε) : Prop :=
  letI := (D r).topology
  d.IsDualHeadWordSorted a ∧ d.IsPrecedenceOrdered ∧ d.IsCosocleProduct ω P ∧
    Classification.IsIrreducibleHead P.obj.representation X.obj.representation

end Family

section HilbertFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "Kₕ" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
local notation "Gₕ" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (Kₕ s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))
local notation "Order" r => KPMultisegmentOrdering hn hA Kₕ H c D ε r


set_option maxHeartbeats 3500000 in
include hH hψ in
theorem exists_presentsHead (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {r : ℕ} (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ) (X : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε) :
    letI := (D r).topology
    X.obj.IsIrreducible →
    Classification.HasScalarCharacter X.obj.representation (Subgroup.center (Gₕ r).Extension).subtype ω →
    ∃ (d : Order r) (P : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε), d.PresentsHead a ω P X := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  intro hirr hω
  obtain ⟨-, hcompat, hex, heq, -, -, -, -, hclass⟩ :=
    (kpMultisegmentClassification F n hζ hn hA H hH c hc ψ hψ D ε).2 r
  obtain ⟨d, hcpt, hallowed, Q, hQ, hhead⟩ := hclass X ω hirr hω
  have hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  have hExpDual := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε.inverse
  have hunique : KPReducibilityExponentUnique hn hA Kₕ H c D ε :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε
  obtain ⟨d', hm, hallowed', hsorted⟩ := d.exists_isDualHeadWordSorted hunique hExpDual a ha
  have hweak : d.multisegment.IsWeaklyEquivalent d'.multisegment :=
    (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp _ _).mpr (by rw [hm])
  obtain ⟨P, hP⟩ := (hex d' ω hallowed' ((hcompat d d' ω hweak).mp hcpt)).2
  have hsame : d.multisegment.SameSegments d'.multisegment := by
    unfold KPMultisegment.SameSegments
    rw [hm]
  obtain ⟨e⟩ := (heq d d' ω hallowed hallowed' hsame).2 Q P hQ hP
  let e' := (ObjectProperty.ι _).mapIso e
  exact ⟨d', P, hsorted, hallowed', hP,
    Classification.IsIrreducibleHead.of_equiv (SmoothRep.equivOfIso e') hhead⟩

set_option maxHeartbeats 4500000 in
include hH hψ in
/-- Prove a property of all genuine irreducibles by proving it for the head of
an ordered product, assuming it for every nonisomorphic irreducible constituent. -/
theorem induction_of_cosocleProduct {r : ℕ} (hr : 0 < r) :
    letI := (D r).topology
    ∀ C : SmoothRep.{0,u,u} ℂ (Gₕ r).Extension → Prop,
    (∀ (d : Order r) (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
        (P X : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε),
      d.IsCosocleProduct ω P → P.obj.IsAdmissible → P.obj.HasFiniteLength →
      Classification.IsIrreducibleHead P.obj.representation X.obj.representation →
      (∀ Y : SmoothRep.{0,u,u} ℂ (Gₕ r).Extension, Y.IsIrreducible → Y.IsSubquotient P.obj →
        Nonempty (Y ≅ X.obj) ∨ C Y) → C X.obj) →
    ∀ X : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε, X.obj.IsIrreducible → C X.obj := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  let _ : IsTopologicalGroup (Gₕ r).Extension := (D r).isTopologicalGroup
  intro C step X hirr
  obtain ⟨-, -, -, -, hmult, hcent, -, hclass, -⟩ :=
    (kpMultisegmentClassification F n hζ hn hA H hH c hc ψ hψ D ε).2 r
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  obtain ⟨ω, hω⟩ := hcent X hirr
  obtain ⟨d, P, hp⟩ := exists_presentsHead hζ H hH hn hA c hc ψ hψ D ε a ha ω X hirr hω
  clear hirr hω
  have dual (b : Order r) (Q : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε)
      (hq : b.IsCosocleProduct ω Q) :
      b.contragredient.IsCosocleProduct ω⁻¹ Q.contragredient ∧ Q.obj.IsAdmissible := by
    apply hq.contragredient_of_pos (b.length_pos_of_degree_pos hr)
    exact fun i => kpSegmentContragredientStatement_of_socleHead kpSegmentSocleHead
      F n hζ hn hA H hH c hc ψ hψ D ε (b.segments i)
  induction d using (KPMultisegmentOrdering.wellFounded_dualWordLT (hn := hn) (hA := hA)
      (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε) a r).induction generalizing P X with
  | h d ih =>
  obtain ⟨hs, ho, hP, hX⟩ := hp
  obtain ⟨hPv, hPa⟩ := dual d P hP
  obtain ⟨_, -, ⟨m, s, hsimple, -⟩, -⟩ := (hmult d ω ho).2 P hP
  have hfl : P.obj.HasFiniteLength := LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength
    (A := P.obj.obj) (n := m) ⟨s, hsimple⟩
  apply step d ω P X hP hPa hfl hX
  intro Y hY hsub
  let Z : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε :=
    ⟨Y, GenuineSmoothRep.property_of_subquotient _ ε hsub P.property⟩
  have hZω := Classification.HasScalarCharacter.of_isSubquotient hP.hasCentralCharacter hsub
  obtain ⟨b, Q, hb⟩ := exists_presentsHead hζ H hH hn hA c hc ψ hψ D ε a ha ω Z hY hZω
  obtain ⟨ht, htord, hQ, hZ⟩ := hb
  obtain ⟨hQv, hQa⟩ := dual b Q hQ
  have hcof := kpCover_compactOpenCofinal (Gₕ r) (D r)
  obtain ⟨hi, j, hj, -⟩ := hZ.admissible_contragredient hcof hQa
  have hcommon : KPGenuineSmoothRep.HasSocleSubquotient Q.contragredient P.contragredient :=
    ⟨Z.contragredient, hi, ⟨SmoothRep.ofHom j, hj⟩, hsub.contragredient hcof⟩
  rcases KPMultisegmentOrdering.dualWordLT_or_weaklyEquivalent hζ H hH hn hA c hc ψ hψ D ε
    a ha hr b d ht hs ω⁻¹ ω⁻¹ Q.contragredient P.contragredient hQv hPv hcommon with hlt | he
  · exact Or.inr (ih b hlt Z Q ⟨ht, htord, hQ, hZ⟩)
  · obtain ⟨e⟩ := (hclass b d ω ω Z X ⟨htord, Q, hQ, hZ⟩ ⟨ho, P, hP, hX⟩).1.mpr ⟨he, rfl⟩
    exact Or.inl ⟨(ObjectProperty.ι _).mapIso e⟩

end HilbertFamily

end Langlands.KazhdanPatterson
