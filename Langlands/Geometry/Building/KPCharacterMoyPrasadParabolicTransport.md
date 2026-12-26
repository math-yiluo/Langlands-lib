# The strict normal basis and the unramified description

The two main results in `KPCharacterMoyPrasadParabolicTransport` are deductions
from `CharacterMoyPrasadParabolicStatement` in `KPCharacterMoyPrasadParabolic`.
The second uses `CharacterMoyPrasadDescentStatement` in
`KPCharacterMoyPrasad` as well. These deductions connect the parabolic
factorization in Moy–Prasad, *Jacquet functors and unrefined minimal
K-types*, Theorem 4.2, p. 106, to the strict groups and rational
intersection of §3.2, pp. 102–103. The character filtration and all
depths are those of `KPCharacterMoyPrasad`.

## Shrinking the ambient group of a normal basis

`compactOpenNormalBasis_of_le` is a fact about an arbitrary topological
group \(H\). Let \(B\) be a compact-open normal basis relative to a
subgroup \(K_0\), and let \(K_1\le K_0\) be a subgroup that contains every
member of \(B\). Then \(B\) is also a compact-open normal basis relative to
\(K_1\). Each member is normal in \(K_1\) because conjugation by an element
of \(K_1\) is conjugation by an element of \(K_0\). Openness, compactness
and the basis property at the identity do not involve the ambient
subgroup.

## Normality in the strict group

`characterMoyPrasadPlus_normalBasis_of_parabolic` uses a translated
apartment presentation of an arbitrary reduced point \(y\). The assumed
basis relative to \(G_{y,r}\) has members \(G_{y,s}\) for \(s>r\).
Antitonicity gives \(G_{y,r+}\le G_{y,r}\), and each member lies in
\(G_{y,r+}\) by the very same depth witness \(s\). Applying
`compactOpenNormalBasis_of_le` restricts normality to this intermediate subgroup and preserves the
identity basis and its compactness and openness. This works also at
\(r=0\). Every member has positive depth and hence the two ordered
factorizations of the parabolic statement.

## Inverse images from the maximal unramified extension

`characterMoyPrasadParabolic_comap_of_descent` fixes any comparison torus
and apartment lift. Write \(U_{x,r}\) for the upstairs group at the lifted
point and \(\iota\) for the rational extension homomorphism. It uses the
families

\[
g\,\iota^{-1}(U_{x,r})\,g^{-1},\qquad
g\,\iota^{-1}\left(\bigvee_{s>r}U_{x,s}\right)g^{-1}.
\]

The first and second clauses of descent identify the two inverse images
in the original chart. The apartment and action formulas then identify
these entire families with the weak and strict character groups at
\(g\cdot x\). Substituting both equalities transfers the simultaneous
factorization, with the same projected Levi point and radical depth
groups, and the same deeper basis relative to the parahoric, the weak
group and the strict group. This argument uses the strict descent identity
directly and requires no general interchange of inverse images and joins.
