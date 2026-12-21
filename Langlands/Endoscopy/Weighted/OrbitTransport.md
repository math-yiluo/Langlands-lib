# Transport to a common Lie orbit

Waldspurger, *Le lemme fondamental pondéré tordu*, §5.4, p. 155, uses
the rational identification $\bar\psi[y]$ to write the contributions of
different twists on the same Lie algebra. This module isolates the
naturality of the `LieOrbitFactor` calculation used for that identification.

A `LieOrbitFactor.Transport` consists of a group homomorphism $f$ and a
map $p$ of pointed spaces. Both commute with the Galois action, and
$p(gv)=f(g)p(v)$. These hypotheses give a homomorphism of stabilizers,
hence a homomorphism `coeff` of the abelian coefficient groups via their
specified identifications with the stabilizers. Equivariance on the
stabilizers gives `coeff_action`.

If $gx$ is rational, then $f(g)x'=p(gx)$ is rational as well. For its
cohomology class `class_move` computes the cocycle at each $\sigma$ using

$$
 f(g)^{-1}\sigma(f(g))=f(g^{-1}\sigma(g)).
$$

Thus the locally constant class maps to the class of the transported
point. If the target character pulls back to the source character on
locally constant cohomology, evaluation of the characters agrees.
Multiplying across by the base values gives `factor_mul`. When those
values agree, `factor_eq` cancels their common nonzero value. The
comparison concerns points on the given stable orbit. No injectivity or
surjectivity of either map is needed there, and the calculation makes no
claim about the extension by zero outside the orbit.
