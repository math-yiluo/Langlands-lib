import Langlands.Global.Arithmetic.HenniartCyclicCommonBaseRealizationStatement
import Langlands.Global.Arithmetic.HarrisProposition48SpacedData

/-! # Common CM bases of even real degree for the two sides of a cyclic step -/

set_option autoImplicit false

universe uK

namespace Langlands.Global

open NumberField Weil.Local Henniart.Numerical GeneralPosition LocalFactor.CommonClosure
open AdelicFunctoriality CompletionPadic

/-- `HenniartCyclicCommonBaseRealizationStatement` with one more conclusion: the lower CM
base `F` has even real degree (`Harris.HasEvenRealDegree F`), as Henniart's common base
does, since it contains a real quadratic field (Henniart 2001, §5.1). Nothing else is
changed. -/
def HenniartCyclicCommonBaseRealizationEvenStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : CyclicPrimeStep.{uK} p)
    (B : Extension S.base) (T : Extension S.top),
    letI := S.base.canonicalTopology
    letI := S.top.canonicalTopology
    ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : NumberField F) (_ : NumberField E)
      (_ : IsCMField F) (_ : IsCMField E) (_ : Algebra F E) (_ : IsGalois F E)
      (v : FinitePlace F) (w : FinitePlacesAbove E v)
      (ι : FiniteCompletion F v ≃+* S.base.Carrier)
      (κ : FiniteCompletion E w.1 ≃+* S.top.Carrier),
      Module.finrank F E = S.degree ∧
      (∀ w' : FinitePlacesAbove E v, w' = w) ∧
      residuePrime v = p ∧ residuePrime w.1 = p ∧
      Continuous ι ∧ Continuous ι.symm ∧ Continuous κ ∧ Continuous κ.symm ∧
      (∀ x : FiniteCompletion F v, κ (FiniteExtension.completionMap v w.1 x) = S.embedding (ι x)) ∧
      Harris.HasCommonBaseConfigurations S.base B v ι ∧
      Harris.HasCommonBaseConfigurations S.top T w.1 κ ∧
      Harris.HasEvenRealDegree F

end Langlands.Global
