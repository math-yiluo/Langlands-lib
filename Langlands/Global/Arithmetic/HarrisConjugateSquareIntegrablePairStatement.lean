import Langlands.Global.Arithmetic.HarrisAuxiliaryConjugatePairStatement
import Langlands.Automorphic.SquareIntegrableComponent
import Langlands.Global.Factors.CuspidalPairPoleStatement

/-!
# The square-integrable conjugate pair of a conjugate self-dual cuspidal class

Two inputs of Clozel's global transfer to the division algebra at the conjugate pair of
places `v`, `v̄ = conjPlace E v` of a CM field `E`:

* a conjugate self-dual cuspidal class with a supercuspidal component at `v` has a
  representative and one spectral presentation of it whose local components are
  irreducible and admissible at every finite place and supercuspidal and
  square-integrable at `v` and at `v̄`;
* a conjugate self-dual cuspidal realization is trivial on the split centre
  `A_(GL_n)`.

Both are statements, not proved here. See `HarrisConjugateSquareIntegrablePairStatement.md`.
-/

universe u uV

set_option autoImplicit false

open NumberField Langlands.Automorphic

namespace Langlands.Global.Harris

/-- **The square-integrable conjugate pair.** A conjugate self-dual cuspidal class `c` of
`GL_{r+1}` over a CM field `E` with a supercuspidal component at the finite place `v`
(witnessed by a presentation with factors in any universe) has a representative `S` and a
spectral presentation `P` of `S`, with factors in the universe of `E`, whose local
components are irreducible and admissible at every finite place, and supercuspidal and
square-integrable modulo the centre at `v` and at the conjugate place `conjPlace E v`. -/
def ConjugateSelfDualSquareIntegrablePairStatement : Prop :=
  ∀ (E : Type u) [Field E] [NumberField E] [IsCMField E] [CompactSpace (AdeleQuotient E)]
    (r : ℕ) (c : CuspidalOperatorRealization.IsoClass E r) (v : FinitePlace E),
    c.IsConjugateSelfDual →
    c.HasSupercuspidalComponent.{u, uV} v →
    ∃ (S : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{u, u} S),
      S.isoClass = c ∧
      (∀ p : FinitePlace E,
        (P.localComponent p).IsIrreducible ∧ (P.localComponent p).IsAdmissible) ∧
      (P.localComponent v).IsSupercuspidal ∧
      (P.localComponent (conjPlace E v)).IsSupercuspidal ∧
      (P.localComponent v).IsSquareIntegrable ∧
      (P.localComponent (conjPlace E v)).IsSquareIntegrable

/-- **Triviality on the split centre.** A conjugate self-dual cuspidal realization of
`GL_{r+1}` over a CM field is trivial on the split centre `A_(GL_{r+1})`: invariant under
the scalar matrices of the ideles with finite part `1` and one and the same positive real
component at every archimedean place (`CuspidalPairPoles.IsTrivialOnSplitCentre`). -/
def ConjugateSelfDualSplitCentreStatement : Prop :=
  ∀ (E : Type u) [Field E] [NumberField E] [IsCMField E] [CompactSpace (AdeleQuotient E)]
    (r : ℕ) (S : CuspidalOperatorRealization E r),
    S.isoClass.IsConjugateSelfDual →
    CuspidalPairPoles.IsTrivialOnSplitCentre S

end Langlands.Global.Harris
