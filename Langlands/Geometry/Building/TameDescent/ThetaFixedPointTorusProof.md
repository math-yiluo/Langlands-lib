# Bounded maximal split torus points fix the given fixed point

`thetaFixedPointTorus` proves `ThetaFixedPointTorusStatement`, whose setting
is the reduced building of a connected reductive group `H` over `K = F^ur`
for a nonarchimedean local field `F`, with a finite group `Θ` of order prime
to the residue characteristic. The integer ring of `K` is a Henselian
discrete valuation ring with algebraically closed residue field, which the
apartment and torus-lifting steps below use. Two auxiliary
lemmas are used. A homomorphism into `H` that is fixed by every `θ t`
factors through a fixed-point representation `c : C → H`. A homomorphism
from a connected group locally of finite type over a field into `C` factors
through every open subgroup `j : G → C`, that is, every homomorphism of group
schemes that is an open immersion. For the second, the preimage of the
open image is open. It is closed by `isClosed_of_isOpen_of_mul_inv_mem` and
contains the identity, so it is everything.

The proof uses the prescribed maximal split torus of the connected fixed
group. Its composite into the ambient group is a closed split torus
homomorphism fixed by the action. The fixed-facet construction gives a
bounded fixed subset in a common apartment through the given point. Its
origin admits short steps from every cocharacter of the prescribed torus
in the new chart.

The equivariant central torus lift in the neutral model contains the
ambient conjugate of this torus. Fixation of the short steps and equality
of the ambient character values give pointwise fixation of that conjugate.
Its bounded points belong to the neutral model, so they fix the given point.

The fixed-point representation factors the new torus homomorphism through
the fixed group. The open subgroup pulls back to an open subgroup of the
split source. This subgroup is also closed and contains the identity, so
connectedness gives a factorization through the connected group in the
statement. The resulting split torus has the original split rank. Rational
conjugacy of maximal split tori gives the required conjugating point.

The main inputs are Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), Proposition 12.2.4 and Lemma 12.2.5, pp. 441–443, and §12.3.1(2),
pp. 443–444. The quotient-root argument uses the integral reflection of
Proposition 9.4.9, pp. 349–350, and Theorem 9.4.22, pp. 355–356, with the
root comparison of Proposition 9.4.23, p. 357. Lemma 9.4.33, p. 362, gives
the central-torus interpretation of the resulting vanishing of directions.
