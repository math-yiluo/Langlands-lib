import Langlands.BaseChange.Unitary.UnramifiedUnitaryDatum
import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching

/-! # The unramified unitary regular unit fundamental lemma -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open Langlands.Shimura.KottwitzLocal Langlands.TraceFormula
open scoped BigOperators

namespace Langlands.BaseChange.Unitary

universe u v

local instance {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n) : MeasurableSpace D.H := borel _
local instance {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n) : BorelSpace D.H := ⟨rfl⟩

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- The stable unit fundamental lemma at regular semisimple elements, with centralizer
measures transported by ambient conjugation. This is the unramified unitary specialization
of Kottwitz (1986), §1, Theorem and Corollary, pp. 243–244. -/
def UnramifiedUnitaryRegularUnitFundamentalLemma : Prop :=
  ∀ (n : ℕ) (D : UnramifiedUnitaryDatum.{u, v} n) (γ : D.G)
    (hγ : D.IsRegularSemisimple (γ : D.H)),
    let idG := MonoidHom.id D.G
    let twist := D.twist.toMonoidHom
    let Xs : Set D.G := {x | ∃ h : D.H, MulAut.conj h γ.val = x.val}
    let Ys : Set D.H := {δ | ∃ h : D.H, MulAut.conj h γ.val = D.norm δ}
    let fG : D.G → ℂ := Set.indicator (D.KG.subgroup : Set D.G) (fun _ => 1)
    let fH : D.H → ℂ := Set.indicator (D.KH.subgroup : Set D.H) (fun _ => 1)
    Nonempty (ConjugacyRepresentatives idG Xs) ∧
    Nonempty (ConjugacyRepresentatives twist Ys) ∧
    ∀ (rG : ConjugacyRepresentatives idG Xs) (rH : ConjugacyRepresentatives twist Ys)
      (mG : Measure D.G) (mH : Measure D.H),
      mG.IsHaarMeasure → mH.IsHaarMeasure → mG.IsMulRightInvariant → mH.IsMulRightInvariant →
      mG (D.KG.subgroup : Set D.G) = 1 → mH (D.KH.subgroup : Set D.H) = 1 →
      ∀ (oG : RegularOrbitalMeasures idG mG Xs) (oH : RegularOrbitalMeasures twist mH Ys)
        (ν : Measure (D.centralizer γ)),
        ν.IsHaarMeasure →
        (∀ i, ∃ (h : D.H) (hh : MulAut.conj h γ.val = (rG.rep i).val.val),
          oG.centralizer (rG.rep i) = Measure.map (D.centralizerConj hγ h hh) ν) →
        (∀ i, ∃ (h : D.H) (hh : MulAut.conj h γ.val = D.norm (rH.rep i).val),
          oH.centralizer (rH.rep i) = Measure.map (D.twistedCentralizerConj hγ h hh) ν) →
        (∀ i, Integrable (twistedOrbitFunction idG (rG.rep i : D.G) fG)
          (oG.quotient (rG.rep i))) ∧
        (∀ i, Integrable (twistedOrbitFunction twist (rH.rep i : D.H) fH)
          (oH.quotient (rH.rep i))) ∧
        (∑ i : Fin rG.count, twistedOrbitalIntegral idG (rG.rep i : D.G)
          (oG.quotient (rG.rep i)) fG) =
        ∑ i : Fin rH.count, twistedOrbitalIntegral twist (rH.rep i : D.H)
          (oH.quotient (rH.rep i)) fH

end Langlands.BaseChange.Unitary
