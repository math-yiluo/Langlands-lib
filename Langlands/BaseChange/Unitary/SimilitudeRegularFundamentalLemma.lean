import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizers
import Langlands.BaseChange.Unitary.SimilitudeSatake
import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching

/-! # The regular stable base-change identities for unitary similitudes -/

noncomputable section

set_option autoImplicit false

open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open Langlands.TraceFormula MeasureTheory

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

private def SimilitudeModel.centralizerIdEquiv {S : Type*} [CommRing S] [TopologicalSpace S]
    {n : ℕ} (C : SimilitudeModel S n) (x : C.G) :
    C.centralizer x ≃ₜ* twistedCentralizer (MonoidHom.id C.G) x := by
  rw [twistedCentralizer_id]

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

/-- Regular stable matching for arbitrary Schwartz–Bruhat functions. The ordinary
and twisted classes admit finite representative families, and the quotient measures
are compatible with the volume-one ambient Haar measures and the transported Haar
measure on the regular centralizer. All the orbit functions are integrable and the
two stable sums agree. -/
def RegularStableMatching (f : SchwartzBruhat D.base.G) (φ : SchwartzBruhat D.upper.G) : Prop :=
  ∀ γ : D.base.G, ∀ hγ : D.base.IsRegularSemisimple γ,
    let X : Set D.base.G := {x | D.base.IsStablyConjugate γ x}
    let Y : Set D.upper.G := {δ | D.IsNormOf γ δ}
    let idG := MonoidHom.id D.base.G
    let σ := D.action.toMonoidHom
    Nonempty (ConjugacyRepresentatives idG X) ∧ Nonempty (ConjugacyRepresentatives σ Y) ∧
      ∀ (rF : ConjugacyRepresentatives idG X) (rL : ConjugacyRepresentatives σ Y)
        (μ : Measure (D.base.centralizer γ)), μ.IsHaarMeasure →
        ∀ (hF : ∀ x : X, {h : D.base.H //
              MulAut.conj h (D.base.matrixUnit γ) = D.base.matrixUnit x.val})
          (hL : ∀ δ : Y, {h : D.upper.H //
              MulAut.conj h (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ.val)}),
          let transports
              (oF : RegularOrbitalMeasures idG D.base.normalizedHaar X)
              (oL : RegularOrbitalMeasures σ D.upper.normalizedHaar Y) : Prop :=
            (∀ x : X, oF.centralizer x = μ.map
              (((D.base.centralizerConj hγ (hF x).val (hF x).property x.property.1).trans
                (D.base.centralizerIdEquiv x.val)) : D.base.centralizer γ → _)) ∧
            (∀ δ : Y, oL.centralizer δ = μ.map
              ((D.twistedCentralizerConj hγ (hL δ).val (hL δ).property δ.property.1) :
                D.base.centralizer γ → _))
          (∃ oF oL, transports oF oL) ∧
            ∀ oF oL, transports oF oL →
              (∀ i : Fin rF.count, Integrable
                (twistedOrbitFunction idG (rF.rep i : D.base.G) (f : D.base.G → ℂ))
                (oF.quotient (rF.rep i))) ∧
              (∀ i : Fin rL.count, Integrable
                (twistedOrbitFunction σ (rL.rep i : D.upper.G) (φ : D.upper.G → ℂ))
                (oL.quotient (rL.rep i))) ∧
              rF.signedOrbitalIntegral oF (fun _ => 1) f =
                rL.signedOrbitalIntegral oL (fun _ => 1) φ

/-- The regular stable fundamental lemma for spherical test functions on `GU(h)`
over a cyclic unramified étale algebra. -/
def UnramifiedSimilitudeRegularFundamentalLemma : Prop :=
  ∀ (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)
    (f : SchwartzBruhat D.base.G) (φ : SchwartzBruhat D.upper.G),
    IsNormPair D f φ → RegularStableMatching D f φ

/-- The regular stable fundamental lemma for the two hyperspecial units of `GU(h)`. -/
def UnramifiedSimilitudeRegularUnitFundamentalLemma : Prop :=
  ∀ D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n,
    RegularStableMatching D D.base.sphericalUnit D.upper.sphericalUnit

end Langlands.BaseChange.Unitary
