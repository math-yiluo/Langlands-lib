import Langlands.Automorphic.Unramified.WeakTransfer
import Langlands.Automorphic.OperatorArithmeticTransportClasses

/-! # Cuspidal classes with the same induced Euler polynomials are Galois conjugate

Henniart–Herb 1995, Lemmas 8.11 and 8.13 (printed pp. 177–179): let `E/F` be a finite Galois
extension of number fields. Two cuspidal automorphic representations of `GL_n` over `E` whose
induced Euler polynomials agree at almost every finite place of `F` are Galois conjugate.
This module states the proposition and does not prove it. See the paired Markdown.
-/

noncomputable section

universe uF uE uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open Langlands.Automorphic.CuspidalOperatorRealization

/-- Let `E/F` be a finite Galois extension of number fields, `E` with compact adele quotient,
and `T`, `T'` cuspidal operator realizations of `GL_{q+1}` over `E` with spectral presentations
`P`, `P'`. Suppose that at cofinitely many finite places `v` of `F` both spectral systems are
defined at every place of `E` above `v` and have the same induced Euler polynomial at `v` (`SpectralSystem.inducedEulerPolynomial`: the product over the
places `w` above `v` of the Euler polynomial at `w` evaluated at `X ^ f(w|v)`). Then the class
of `T'` is the conjugate of the class of `T` by some element of `Gal(E/F)`. -/
def InducedEulerCuspidalFiberStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [CompactSpace (AdeleQuotient E)] {q : ℕ}
    (T T' : CuspidalOperatorRealization E q)
    (P : CuspidalSpectralPresentation.{uE, uW} T)
    (P' : CuspidalSpectralPresentation.{uE, uW} T'),
    (∀ᶠ v : FinitePlace F in Filter.cofinite,
      ∃ (h : ∀ w : FinitePlacesAbove E v, w.1 ∉ P.spectralSystem.exceptional)
        (h' : ∀ w : FinitePlacesAbove E v, w.1 ∉ P'.spectralSystem.exceptional),
        SpectralSystem.inducedEulerPolynomial P.spectralSystem v h =
          SpectralSystem.inducedEulerPolynomial P'.spectralSystem v h') →
    ∃ σ : E ≃ₐ[F] E, T.isoClass.IsGaloisConjugate σ T'.isoClass

end Langlands.Automorphic.Unramified
