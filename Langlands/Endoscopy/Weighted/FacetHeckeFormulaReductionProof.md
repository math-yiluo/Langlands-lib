# From the orbit identities to the height probability

`heckeFormulaReduction` proves `HeckeFormulaReductionStatement` of
`FacetHeckeOrbit`. This is the analytic and algebraic reduction in
Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées* (2009), Proposition 4.5, pp. 1780–1782. The proof
assumes `HeckeOrbitStatement`, `IwahoriIndexStatement` and
`BernsteinRealizationStatement`. It computes one coefficient at a time.

Write \(A\) for the grade kernel, \(h\) for `J.heightVector` and
\(\mu\) for `RationalLie.groupHaar Y.base.model`. The coefficient at
\(H\) of the monomial \([h(mk)]\) is the indicator of the character-height
fibre defining `J.fibreLaw`. Indeed, evaluation is injective and sends
the height vector to the character height. This fibre is open by local
constancy, so integrating its indicator on \(A\) and dividing by
\(\mu(A)\) gives the required probability, including when the fibre is
empty.

Use the orbit factorization \(m=day_0b'z_0c\), with \(y_0,z_0\) in the
alcove fixer \(L\). The factor \(d\) adds \(\ell=\mathrm{flatHeight}(l_4)\)
to the height. Consequently the test for the remaining product is
\(f(g)=[h(g)]_{-\ell+H}\), where the subscript takes a coefficient.
It is continuous by local constancy and invariant on the right under
the integral subgroup. The two height identities in `HeckeOrbitStatement`
give the corresponding identities for \(f\).

Local constancy of the grade action makes \(A\) open, hence closed
in the compact fixer. Reductivity gives right invariance of \(\mu\).
Apply `HeckeAverage.triple` to \(a,b',c\), using the index equalities
for \(n_5,n_2^{-1}n'n_1,n_1^{-1}\) in that order. The resulting three
integrals, each divided by \(\mu(L)\), are the three Hecke actions under
the Bernstein realization, evaluated at the identity on the spherical
vector. Its values are precisely the height monomials. Multiplication
by \([\ell]\) changes the coefficient at \(H\) to the coefficient at
\(-\ell+H\) of the unshifted expression. The inverse product of the
three indices supplies the scalar in `Transport.formula`.
