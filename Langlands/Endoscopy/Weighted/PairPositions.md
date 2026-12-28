# One integral toral target for all rational classes

In the exceptional unramified case of Halleck-Dubé, Lemmas 16.20 and 16.21
(pp. 158–160), the rational classes in a stable orbit can be studied on
one affine Springer fibre. `LocalLieFamily.PairPositions` gives the
choices needed for this comparison. The construction uses the local Lie
family with its toral Levi model, a regular toral point \(Z\), and
`PairDiagonalization` of the pinned vector \(y\) at \(Z\) and the specified
root. It retains the positive exceptional root and the bound on the defect
of the pinned diagonalizer from `UnramifiedPairDefect`.

Write \(L\) for the inertia fixed field and \(g\) for that diagonalizer.
The target is \(Y=g\cdot y_L\), integral over \(L\). For each rational
class \(c\) the field `change` gives a point \(d_c\) of the Levi over
\(L\) sending the chosen endpoint of \(c\) to \(Y\).
`pairPositions_nonempty` first uses geometric conjugacy to diagonalize
the endpoints over finite unramified extensions. `FiniteDiagonalization.same_target`
extends each such point to \(L\) and checks equality of the Lie vectors
after the injective extension to the separable closure. At the distinguished
class the endpoint already equals \(m\cdot y\) for a rational \(m\), so
we take \(d_c=g m^{-1}\).

Put \(\delta_d(\sigma)=d\,\sigma(d)^{-1}\) for \(\sigma\) in
\(\operatorname{Gal}(L/F)\). The offset
\(\delta_{d_c}(\sigma)\delta_g(\sigma)^{-1}\) fixes \(Y\), since both
defects send \(\sigma(Y)\) to \(Y\). The centralizer of the regular toral
target identifies this stabilizer with the image of the pinned torus.
Thus the offsets lie in that torus and are trivial at the distinguished
class. The same stabilizer argument puts the translations of the endpoint
centralizer in the torus after conjugation by \(d_c\).

For a normalized family `support` identifies membership in the base
support with nonemptiness of `positions c`. These are the \(w\) with
\(w^{-1}\cdot Y\) integral and \(w^{-1}\delta_{d_c}(\sigma)\sigma(w)\)
integral for every \(\sigma\). Given representatives modulo the transported
translations on the left and the integral model subgroup on the right,
`count` gives the extended cardinality of their index type as the base
coset count. Both assertions specialize `UnramifiedCosetCount` by the
common target equality. The choice of representatives is a hypothesis
of the count formula.
