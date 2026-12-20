import Langlands.Endoscopy.Tempered.SimultaneousTestsStatement
import Langlands.Endoscopy.Tempered.CliffordRestrictionStatement
import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.TraceFormula.TwistedOrbitalConjugation

/-! # Transport of the orbital sums in a localized comparison -/

noncomputable section
namespace Langlands.Endoscopy.Tempered.Simultaneous
open MeasureTheory TraceFormula BaseChange QuotientIntegration HarmonicAnalysis
attribute [local instance] quotientMeasurable quotientBorel
universe g g' f f'

namespace Orbits
variable {F : Type f} {F' : Type f'} {S : Space.{g,f} F} {T : Space.{g',f'} F'}

/-- Identify representatives up to conjugacy after changing coordinates. The
centralizer measure is transported first by `e` and then by conjugation. -/
def SameClass (e : S.G ≃ₜ* T.G) {δ : S.G} {γ : T.G}
    (A : LeviOrbitMeasure S.μ (MonoidHom.id S.G) δ)
    (B : LeviOrbitMeasure T.μ (MonoidHom.id T.G) γ) : Prop :=
  ∃ (x : T.G) (h : γ = twistedConj (MonoidHom.id T.G) x (e δ)),
    (h ▸ B : LeviOrbitMeasure T.μ (MonoidHom.id T.G)
      (twistedConj (MonoidHom.id T.G) x (e δ))).center =
    Measure.map (twistedCentralizerConj (MonoidHom.id T.G) x (e δ))
      (Measure.map (twistedCentralizerEquiv e (MonoidHom.id S.G) (MonoidHom.id T.G)
        (fun _ => rfl) δ) A.center)

/-- The two quotient measures are forced by the compatible ambient and
centralizer measures. -/
theorem SameClass.integral {e : S.G ≃ₜ* T.G} {δ : S.G} {γ : T.G}
    {A : LeviOrbitMeasure S.μ (MonoidHom.id S.G) δ}
    {B : LeviOrbitMeasure T.μ (MonoidHom.id T.G) γ}
    (h : SameClass (S := S) (T := T) e A B) (he : Measure.map e S.μ = T.μ) (φ : T.G → ℂ) :
    orbitalIntegral δ A.quotient (φ ∘ e) = orbitalIntegral γ B.quotient φ := by
  obtain ⟨x,rfl,hB⟩ := h
  let c := twistedCentralizerEquiv e (MonoidHom.id S.G) (MonoidHom.id T.G) (fun _ => rfl) δ
  let q := twistedOrbitQuotientEquiv e (MonoidHom.id S.G) (MonoidHom.id T.G) (fun _ => rfl) δ
  let d := twistedCentralizerConj (MonoidHom.id T.G) x (e δ)
  let r := twistedQuotientConj (MonoidHom.id T.G) x (e δ)
  let := isMulRightInvariant_map c A.center
  have hq : IsCompatible _ T.μ (Measure.map c A.center) (Measure.map q A.quotient) := by
    rw [← he]
    exact isCompatible_map_twistedOrbit e (MonoidHom.id S.G) (MonoidHom.id T.G)
      (fun _ => rfl) δ S.μ A.center A.quotient A.compatible
  have hr := isCompatible_twistedQuotientConj (MonoidHom.id T.G) x (e δ)
    (Measure.map c A.center) T.μ (Measure.map q A.quotient) hq
  have hc := isClosed_twistedCentralizer (MonoidHom.id T.G) continuous_id
    (twistedConj (MonoidHom.id T.G) x (e δ))
  have hν := B.compatible.smul_eq_smul hc hr (a := 1) (b := 1)
    (one_smul _ _).symm (hB.symm.trans (one_smul _ _).symm)
  rw [one_smul, one_smul] at hν
  rw [← hν]
  exact ((integrable_and_twistedOrbitalIntegral_map_equiv e (MonoidHom.id S.G)
    (MonoidHom.id T.G) (fun _ => rfl) δ A.quotient φ).2).symm.trans
    (twistedOrbitalIntegral_twistedQuotientConj (MonoidHom.id T.G) x (e δ)
      (Measure.map q A.quotient) φ).symm

/-- The raw sum on functions, including tests before averaging. -/
def raw (O : Orbits S) (φ : S.G → ℂ) : ℂ :=
  ∑ i, O.weight i * orbitalIntegral (O.point i) (O.measure i).quotient φ

/-- A bijection of the weighted rational classes over one regular parameter. -/
structure Coordinates (e : S.G ≃ₜ* T.G) (O : Orbits S) (O' : Orbits T) where
  index : Fin O.n ≃ Fin O'.n
  weight : ∀ i, O.weight i = O'.weight (index i)
  orbit : ∀ i, SameClass (S := S) (T := T) e (O.measure i) (O'.measure (index i))

variable {O : Orbits S} {O' : Orbits T} {e : S.G ≃ₜ* T.G}

theorem Coordinates.raw_comp (h : Coordinates e O O') (he : Measure.map e S.μ = T.μ)
    (φ : T.G → ℂ) : O.raw (φ ∘ e) = O'.raw φ := by
  unfold raw
  rw [← Equiv.sum_comp h.index]
  exact Finset.sum_congr rfl fun i _ => by rw [h.weight i, (h.orbit i).integral he]

end Orbits
end Langlands.Endoscopy.Tempered.Simultaneous
