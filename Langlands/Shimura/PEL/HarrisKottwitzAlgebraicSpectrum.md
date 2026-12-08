# The algebraic spectrum of the Harris quotient

`HarrisHilbertSpectrum.formSummand` is the space of automorphic forms obtained
from the canonical finite vectors of a Hilbert summand by multiplying their
representatives by the inverse adelic scale character.

On the compact quotient for division data, `formSummand_isInternal` gives an
internal direct sum of the forms with the prescribed inverse positive scalar
character. Twisting a form by the adelic scale character makes it invariant
under the positive real scalars and puts its Hilbert class in the classical
cuspidal image. Every Hilbert vector is cuspidal because the division group
has no proper rational parabolic subgroup. The classical cuspidal algebraic
decomposition therefore expresses this Hilbert class as a finite sum of
orthogonal projections onto the given summands. These projections are
canonical finite vectors. Applying the inverse scale realizations and
injectivity of the scale twist gives the sum of forms. Hilbert orthogonality
gives algebraic independence.

The comparison identifies the algebraic occurrences with the Hilbert ones
in the spectral side of Kottwitz's compact trace formula
(*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §4, equation (4.1)).
