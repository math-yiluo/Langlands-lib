# Equivariance on the whole action space

`SectionExtensionEquivarianceStatement` abstracts the equivariance needed
for the twisting operation in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§2.1–2.2, printed pp. 30–31. The comparison over the regular
open in Lemma 2.1.1 is equivariant. This statement gives a criterion for
equivariance of its extension over the entire space.

Let a flat separated group $G$ over $S$ act on $Z$. Let $\chi:Z\to C$
be invariant and $\epsilon$ a section. Write $I$ for the stabilizer and
$J=\epsilon^*I$. Assume $J$ flat over $C$ and the orbit map
$(g,c)\mapsto g\epsilon(c)$ quasi-compact and schematically dominant
in $Z$, with image contained in an open $U$.

For a homomorphism $f:\chi^*J\to I$, `sectionValue` evaluates it on a
test point $x$ and an element $j$ of $J$ over $\chi(x)$, then uses
`stabilizerValue` to take the ambient group element. If $f$ satisfies
`IsSectionExtension` on $U$, the statement asserts `IsEquivariantExtension`.
In formulas, on every test scheme,
$$
f(gx,j)=g f(x,j)g^{-1}.
$$
The definition takes the two base equalities for $j$ explicitly.
Invariance identifies $\chi(gx)$ with $\chi(x)$.
