# Proof by contraction in the rational levels

The theorem `Langlands.Endoscopy.Generic.evenFiltration` proves
`EvenFiltrationStatement` of `Langlands.Endoscopy.Generic.EvenFiltration`:
for the rational even special orthogonal group, a matrix exponential chart
`e` and the scaled trace pairing \(\beta = c \cdot\) `lieTrace m d`, the
pinned unipotent subgroup is closed, the Whittaker character is locally
constant, and there are the normalized regular point
\(x = \tfrac12\,\)`shift m F`, the derivation \(D = [x, \cdot\,]\), an open
compact lattice \(L\) matching the scaled annihilators under \(D\) and a
contracting sequence \(t_k = s^k\), such that every orbit patch of the
stated form satisfies the ordinary Whittaker lattice tests
`WhittakerLattices`. The proof is an application of `ordinaryFiltration`
(the published proof of `OrdinaryFiltrationStatement` in
`Langlands.Endoscopy.Generic.OrdinaryFiltrationProof`); the work is to
supply its inputs for this group.

## Contraction by the principal torus

Let \(a\) be the principal homomorphism of `evenDirections`, whose
conjugation multiplies the \((j,k)\) entry by \(t^{2l_j}/t^{2l_k}\), where
\(l\) is `level`. In a position with \(l_j \le l_k\), conjugation by
\(a(t)^{-1}\) multiplies the entry by \(t^{2(l_k - l_j)}\) (the private lemma
`entry`); when \(l_j < l_k\) the exponent is at least two. For
\(|s| < 1\) and a member \(u\) of `evenUnipotent`, conjugating \(u\) by
\(a(s^n)^{-1}\) therefore sends the entries in strictly increasing level
positions to \(0\). The remaining entries of \(u\) already agree with the
identity matrix by the membership formula of `evenDatum`, including the
whole middle block, and conjugation leaves them unchanged. This gives
entrywise convergence to the identity (`contracts_val`); applying it also
to \(u^{-1}\) gives convergence in the units topology of the group
(`contracts`).

## Norm estimates

With the entrywise supremum norm on matrices, which is submultiplicative
over the ultrametric field, and \(|t| \le 1\), the same exponents give the
two estimates of the private lemma `estimates`: on matrices vanishing in
the positions with \(l_k \le l_j\), conjugation by \(a(t^{-1})\) multiplies
the norm by at most \(|t|^2\); on matrices vanishing in the positions with
\(l_j < l_k\), conjugation by \(a(t)\) involves only nonnegative exponents
and does not increase the norm.

## The remaining inputs

`evenProjection` supplies the normalized point \(x\), its nilpotence,
\(x^{2m} \neq 0\), the sign condition `EvenNegative`, the derivation \(D\),
the upper projection \(q\) and the polarization conditions; its projection
\(q\) keeps exactly the entries with \(l_j < l_k\). Hence the two level
conditions of `evenDirections` become \(q(y) = y\) for the unipotent
subgroup and \(q(y) = 0\) for the opposite subgroup `evenOpposite`. On the
unipotent direction, `evenDirections` evaluates the Whittaker character,
and the identity \(\beta(x, y) = c \sum_i y_{\mathrm{left}(i),\mathrm{next}(i)}\)
from `evenProjection` turns the inverse of this value into the phase
`inversePhase ψ β x t y`, the additive character at
\(\beta(-t^{-2}x, y)\) (the private lemma `phase`).

The symmetry and nondegeneracy of the scaled trace pairing and the
equivariance of the chart on overlaps come from `adjointChart`; continuity
and scalar compatibility of the conjugation action come from `evenAction`.
Applying `ordinaryFiltration` to the inclusion of the Lie algebra into
matrices, the faithful matrix representation of the group, the torus
action and these estimates gives the lattice \(L\), the sequence
\(t_k = s^k\), the matching of annihilators and the conditional Whittaker
lattice tests.
