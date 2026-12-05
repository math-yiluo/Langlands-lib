import Langlands.Shimura.PEL.HarrisKottwitzRealInputs
import Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence

/-! # The Harris discrete-series packet from existence and finiteness

`HarrisDiscreteSeriesPacketStatement` asks for a nonempty finite list, without
repetition up to `RealRepresentation.IsEquivalent`, of the representations with
`IsPacketMember`. This file splits it into two propositions with the same
hypotheses: some packet member exists (`HarrisDiscreteSeriesExistenceStatement`),
and finitely many representations represent every packet member up to
equivalence (`HarrisDiscreteSeriesFinitenessStatement`). It proves that the two
together imply the packet statement, by choosing one packet member in each
equivalence class. The file states the two propositions and does not prove them. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

/-- A predicate that holds somewhere, all of whose witnesses are related to one of
finitely many given elements by an equivalence relation, has a nonempty finite
transversal: a list of witnesses, pairwise unrelated, to one of which every
witness is related. -/
theorem exists_fin_transversal_of_finite_cover {X : Type*} {r : X → X → Prop}
    (hr : Equivalence r) {p : X → Prop} (hne : ∃ x, p x)
    (hcover : ∃ (m : ℕ) (Q : Fin m → X), ∀ x, p x → ∃ i, r x (Q i)) :
    ∃ (k : ℕ) (f : Fin k → X), 0 < k ∧ (Pairwise fun i j => ¬ r (f i) (f j)) ∧
      (∀ i, p (f i)) ∧ ∀ x, p x → ∃ i, r x (f i) := by
  classical
  obtain ⟨m, Q, hQ⟩ := hcover
  let s : Setoid {x // p x} :=
    { r := fun x y => r x.1 y.1
      iseqv := ⟨fun x => hr.refl x.1, fun h => hr.symm h, fun h h' => hr.trans h h'⟩ }
  -- Each class is sent to the index of a cover element related to its representative.
  let index : Quotient s → Fin m := fun c => Classical.choose (hQ _ (Quotient.out c).2)
  have hindex (c : Quotient s) : r (Quotient.out c).1 (Q (index c)) :=
    Classical.choose_spec (hQ _ (Quotient.out c).2)
  have hinj : Function.Injective index := by
    intro c c' hcc'
    have h1 := hindex c
    have h2 := hindex c'
    rw [← hcc'] at h2
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    exact Quotient.sound (hr.trans h1 (hr.symm h2))
  have : Finite (Quotient s) := Finite.of_injective index hinj
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nonempty (Quotient s) := ⟨Quotient.mk s ⟨x₀, hx₀⟩⟩
  let e : Quotient s ≃ Fin (Nat.card (Quotient s)) := Finite.equivFin (Quotient s)
  refine ⟨Nat.card (Quotient s), fun i => (Quotient.out (e.symm i)).1, Nat.card_pos,
    ?_, fun i => (Quotient.out (e.symm i)).2, ?_⟩
  · intro i j hij hrel
    apply hij
    apply e.symm.injective
    rw [← Quotient.out_eq (e.symm i), ← Quotient.out_eq (e.symm j)]
    exact Quotient.sound hrel
  · intro x hx
    refine ⟨e (Quotient.mk s ⟨x, hx⟩), ?_⟩
    show r x (Quotient.out (e.symm (e (Quotient.mk s ⟨x, hx⟩)))).1
    rw [e.symm_apply_apply]
    exact hr.symm (Quotient.mk_out (s := s) ⟨x, hx⟩)

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- Existence of the discrete series at the dual infinitesimal character: for an
irreducible coefficient with central character `χ` and a Haar measure on the
norm-one slice, some representation in every carrier universe is essentially
discrete series with central character `χ⁻¹` and the infinitesimal character of
the contragredient coefficient. -/
def HarrisDiscreteSeriesExistenceStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
    ∃ P : RealRepresentation.{u,v,w,h} D C, IsPacketMember D C ρ μ χ P

/-- Finiteness of the discrete series at the dual infinitesimal character: under
the same hypotheses, finitely many representations represent, up to
`RealRepresentation.IsEquivalent`, every representation that is essentially
discrete series with central character `χ⁻¹` and the infinitesimal character of
the contragredient coefficient. -/
def HarrisDiscreteSeriesFinitenessStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
    ∃ (m : ℕ) (Q : Fin m → RealRepresentation.{u,v,w,h} D C),
      ∀ P : RealRepresentation.{u,v,w,h} D C,
        IsPacketMember D C ρ μ χ P → ∃ i, P.IsEquivalent (Q i)

/-- Existence and finiteness of the discrete series at the dual infinitesimal
character together give the discrete-series packet. -/
def HarrisDiscreteSeriesPacketReductionStatement [FiniteDimensional L W] : Prop :=
  HarrisDiscreteSeriesExistenceStatement.{u,v,w,a,h} D C ρ →
  HarrisDiscreteSeriesFinitenessStatement.{u,v,w,a,h} D C ρ →
  HarrisDiscreteSeriesPacketStatement.{u,v,w,a,h} D C ρ

/-- `RealRepresentation.IsEquivalent` is an equivalence relation. -/
theorem RealRepresentation.isEquivalent_equivalence :
    Equivalence fun P Q : RealRepresentation.{u,v,w,h} D C => P.IsEquivalent Q :=
  ⟨RealRepresentation.IsEquivalent.refl, RealRepresentation.IsEquivalent.symm,
    RealRepresentation.IsEquivalent.trans⟩

theorem harrisDiscreteSeriesPacketReduction [FiniteDimensional L W] :
    HarrisDiscreteSeriesPacketReductionStatement.{u,v,w,a,h} D C ρ := by
  intro hExists hFinite hρ χ hχ μ hμ
  exact exists_fin_transversal_of_finite_cover (RealRepresentation.isEquivalent_equivalence D C)
    (hExists hρ χ hχ μ hμ) (hFinite hρ χ hχ μ hμ)

end Langlands.Shimura.KottwitzReal
