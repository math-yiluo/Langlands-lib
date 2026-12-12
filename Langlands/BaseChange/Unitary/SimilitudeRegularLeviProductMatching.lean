import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
import Langlands.BaseChange.FundamentalLemmaStatement
import Batteries.Tactic.OpenPrivate

/-! # The regular matching identity on a product Levi -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open Langlands.TraceFormula

open private leviOrdinaryFibre leviTwistedFibre from
  Langlands.BaseChange.Unitary.SimilitudeGlobalComparison

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- The general linear fundamental lemma and smaller-rank similitude matching
give the two regular stable sums on a proper standard Levi with the common
reference measure. -/
def SimilitudeRegularLeviProductMatching
    {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n) : Prop :=
  IsField E.base.M →
  FundamentalLemmaStatement.{0, 0} →
  (∀ (k : ℕ) [NeZero k], k < n →
    ∀ (D : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F k), IsField D.base.M →
      ∀ (f : SchwartzBruhat D.base.G) (φ : SchwartzBruhat D.upper.G),
        IsNormPair D f φ → RegularStableMatching D f φ) →
  ∀ (P : StandardLeviShape E.base.unitary) (m : E.base.standardLevi P)
    (hm : E.base.IsRegularSemisimple m.val),
    E.base.standardLevi P ≠ ⊤ →
    (∀ Q : StandardLeviShape E.base.unitary, E.base.standardLevi Q < E.base.standardLevi P →
      ∀ h : E.base.standardLevi P, MulAut.conj h.val m.val ∉ E.base.standardLevi Q) →
    let PL := E.upperLeviShape P
    let MF := E.base.standardLevi P
    let ML := E.upper.standardLevi PL
    let XL := leviOrdinaryFibre E P m
    let YL := leviTwistedFibre E P m
    ∀ (fP : SchwartzBruhat MF) (φP : SchwartzBruhat ML), IsLeviNormPair E P fP φP →
      ∀ (a : SimilitudeRegularFibreChoices E m.val)
        (o : SimilitudeRegularFibreMeasures E m.val hm a)
        (rF : ConjugacyRepresentatives (MonoidHom.id MF) XL)
        (rL : ConjugacyRepresentatives (E.leviAction P) YL)
        (oF : RegularOrbitalMeasures (MonoidHom.id MF) (E.base.leviHaar P) XL)
        (oL : RegularOrbitalMeasures (E.leviAction P) (E.upper.leviHaar PL) YL)
        (eF : Fin rF.count ≃ Fin a.ordinary.count) (eL : Fin rL.count ≃ Fin a.twisted.count),
        (∀ i, (a.ordinary.rep (eF i)).val = (rF.rep i).val.val ∧
          (oF.centralizer (rF.rep i)).map (fun z => z.val.val) =
            (o.ordinary.centralizer (a.ordinary.rep (eF i))).map Subtype.val) →
        (∀ i, (a.twisted.rep (eL i)).val = (rL.rep i).val.val ∧
          (oL.centralizer (rL.rep i)).map (fun z => z.val.val) =
            (o.twisted.centralizer (a.twisted.rep (eL i))).map Subtype.val) →
        (∀ i, Integrable (twistedOrbitFunction (MonoidHom.id MF) (rF.rep i : MF) fP)
          (oF.quotient (rF.rep i))) →
        (∀ i, Integrable (twistedOrbitFunction (E.leviAction P) (rL.rep i : ML) φP)
          (oL.quotient (rL.rep i))) →
        rF.signedOrbitalIntegral oF (fun _ => 1) fP =
          rL.signedOrbitalIntegral oL (fun _ => 1) φP

end Langlands.BaseChange.Unitary
