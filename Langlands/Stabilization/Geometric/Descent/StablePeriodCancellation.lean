import Langlands.Stabilization.Geometric.Descent.StablePeriodExtraction

/-! # Cancelling noncentral labels in a projected stable expansion -/

noncomputable section

open Langlands.Global MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod GeometricRange TrivialQuotient

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {C : CoefficientFamilies.{0,0,0,0} A} {g : T.space}

namespace CentralPeriod

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {P P' : CentralPeriod ζ S}

def Volume.along (m : P.Volume) (h : P = P') : P'.Volume := h ▸ m

def LiftVolume.along {m : P.Volume} (V : LiftVolume m) (h : P = P') :
    LiftVolume (m.along h) := by
  subst P'
  exact V

theorem Volume.integrates_along {m : P.Volume} {h : P = P'}
    {u : normOne Z S → ℂ} {x : ℂ} (hu : (m.along h).Integrates u x) : m.Integrates u x := by
  subst P'
  exact hu

end CentralPeriod

variable {K : Levels (G.component B.i).G} {hK : HyperspecialOutside S K}
    {hu : χ.TrivialOnBoundedOutside S} {m : (B.period hK hu).Volume} {V : LiftVolume m}
    {R : QuotientChoices Q}

/-- The terms at a second stable label of the same projected test, with
the same central integration and their own rational stable fibre. -/
structure StableRemainder (W : M.Resolved) (C : CoefficientFamilies.{0,0,0,0} A)
    (V : LiftVolume m) (g : T.space) (R : QuotientChoices Q) (a : A.ΔE) where
  base : StableBase A a
  level : Levels (G.component base.i).G
  good : HyperspecialOutside S level
  period : B.period hK hu = base.period good hu
  data : StableSum W C base
  orbits : data.PlainOrbits
  test : orbits.Test (V.along period) g
  finite : (Function.support (test.row R)).Finite

namespace StableRemainder

variable {a : A.ΔE} (J : StableRemainder W C V g R a)

def value (z : normOne q.globalKernel S) : ℂ := ∑ᶠ d, J.test.row R d z

/-- No division by a test evaluation is needed for a term being cancelled. -/
theorem integrates (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (hc : J.orbits.Compares) (hd : J.data.QuotientFormula R) :
    m.Integrates J.value (C.residualTerm elliptic g a) := by
  have hi (d) : (m.along J.period).Integrates (J.test.row R d)
      (J.orbits.summand R d * A.endoscopic a g * 1) := by
    rw [mul_one]
    exact J.test.integrates_row R hsc d
  have ht := (Volume.integrates_finsum_of_ne_zero hi J.finite one_ne_zero).2
  rw [mul_one, ← finsum_mul, J.orbits.summand_eq R hc, ← hd.2] at ht
  exact Volume.integrates_along ht

end StableRemainder

namespace CharacterReduction.Partition

variable {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {X : CharacterReduction M V D A} {Y : StableSum W (X.fixed W.b) B}
    {O : Y.PlainOrbits} {f : normOne q.globalKernel S → U.space} {L : O.Test V g}
    (N : X.Partition R f L)

/-- A second grouping of the labels left unassigned by the extraction of `e`.
Only noncentral stable labels need geometric rows. -/
structure Complement where
  other : Finset A.ΔE
  different : ∀ a ∈ other, a ≠ e
  noncentral : ∀ a ∈ other, ¬ CentralΔE q A a
  covers : ∀ a ∈ (X.fixed W.b).Δell, A.admissibleΔE a → ¬ CentralΔE q A a →
    (X.fixed W.b).residualTerm elliptic g a ≠ 0 → a ∈ other
  rows : ∀ a : ↥other, StableRemainder W (X.fixed W.b) V g R a.val
  index : normOne q.globalKernel S → D.ΔE → Option ↥other
  unused : ∀ z, ∀ b ∈ N.labels z, N.index z b = none → index z b = none →
    (X.plain W.b).residualTerm elliptic (f z) b = 0
  grouped : ∀ z (a : ↥other),
    (∑ b ∈ ((N.labels z).filter (fun b => N.index z b = none)).filter
      (fun b => index z b = some a), (X.plain W.b).residualTerm elliptic (f z) b) *
        weight (ζ := χ) z = (rows a).value z

namespace Complement

variable {N} (H : N.Complement)

theorem upstairs (z : normOne q.globalKernel S) :
    N.remainder z = ∑ a : ↥H.other, (H.rows a).value z := by
  let t := (N.labels z).filter (fun b => N.index z b = none)
  have hz : (∑ b ∈ t.filter (fun b => H.index z b = none),
      (X.plain W.b).residualTerm elliptic (f z) b) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    obtain ⟨hb, h⟩ := Finset.mem_filter.mp hb
    exact H.unused z b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2 h
  unfold remainder
  rw [← Finset.sum_fiberwise t (H.index z), Fintype.sum_option, hz, zero_add, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a _ => H.grouped z a)

theorem downstairs (hn : NoncentralComparison q (X.fixed W.b)) (hg : g ∈ T.adm)
    (hz : ∀ a ≠ e, CentralΔE q A a → A.endoscopic a g = 0) :
    (∑ᶠ (a) (_ : a ≠ e), (X.fixed W.b).residualTerm elliptic g a) =
      ∑ a : ↥H.other, (X.fixed W.b).residualTerm elliptic g a.val := by
  let r := (X.fixed W.b).residualTerm elliptic g
  have hs : Function.support (fun a => ∑ᶠ _ : a ≠ e, r a) ⊆ ↑H.other := by
    intro a ha
    have hne : a ≠ e := by
      rintro rfl
      exact ha (by simp)
    have hr : r a ≠ 0 := by simpa [Function.mem_support, hne] using ha
    have heval : A.endoscopic a g ≠ 0 := right_ne_zero_of_mul hr
    have nc : ¬ CentralΔE q A a := fun h => heval (hz a hne h)
    have had := (((localization A).2.2 X.weyl).2.1 a).mpr
      (PeriodTransfers.allowed_of_eval X.weyl (A.B a.1 a.2) hg heval)
    have hi : (X.fixed W.b).EllipticInputs := (W.supported ⟨_, X.tgt⟩).1
    have hel := ((geometricExpansion (X.fixed W.b)).2 hi).1.2.2
      ⟨B.i, B.ambient⟩ a (left_ne_zero_of_mul hr)
    have hm : a ∈ (X.fixed W.b).Δell := by
      by_contra h
      exact left_ne_zero_of_mul hr (hn.2 ⟨B.i, B.ambient⟩ a hel had nc h)
    exact H.covers a hm had nc hr
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine Eq.trans ?_ (Finset.sum_attach H.other r).symm
  exact Finset.sum_congr rfl fun a ha => by simp [H.different a ha]

include H in
/-- Use noncentral descent and the matched descendant comparison only on
remaining noncentral labels to cancel their periods. -/
theorem cancels (hn : NoncentralComparison q (X.fixed W.b)) (hg : g ∈ T.adm)
    (hz : ∀ a ≠ e, CentralΔE q A a → A.endoscopic a g = 0)
    (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (h : ∀ a, ¬ CentralΔE q A a.val →
      (H.rows a).orbits.Compares ∧ (H.rows a).data.QuotientFormula R) : N.Cancels := by
  have hi (a : ↥H.other) := (H.rows a).integrates hsc (h a (H.noncentral _ a.property)).1
    (h a (H.noncentral _ a.property)).2
  have ht := Volume.Integrates.weighted (fun _ => 1) hi
  simp only [finsum_eq_sum_of_fintype, one_mul] at ht
  rw [Cancels, H.downstairs hn hg hz]
  exact ht.congr (fun z => (H.upstairs z).symm)

end Complement
end CharacterReduction.Partition
end Langlands.Stabilization.Geometric.Descent
