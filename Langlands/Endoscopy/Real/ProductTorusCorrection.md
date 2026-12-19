# Local realization of the diagonal sign and ramification of the two coordinates

`ProductTorusCorrection` treats an orthogonal plane in `ProductGlobalization`
whose diagonal test group consists of the two signs. This case is motivated
by the construction of the diagonal subgroup in Arthur, *The Endoscopic
Classification of Representations. Orthogonal and Symplectic Groups*,
§6.3, pp. 328–329, and the bound on ramified occurrences in Proposition
6.3.1(ii), pp. 319–324 (`arthur-2013-endoscopic-classification`, SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`).
The local sign correction below is derived for the variant with distinct
real markings in `ProductCentralTests`.

## Constructing the character

Fix a finite place $v$ of $K$, write $F=K_v$, and supply `Plane` and
`Plane.Norm` data over $F$ as in `ProductTorusDescent`. For the row $i$,
let $a$ be `T.finitePart i` evaluated on the constant tuple $-1$.
Its square is one. The character `orderCharacter` is
$\chi(x)=a^{\operatorname{ord}_v(x)}$ with the normalized integral order.
Continuity uses the discrete target of the order homomorphism.
`order_zero_unit` compares the completion valuation with the local field
valuation via `topologicalData_vle`, so $\chi$ is trivial on the completed
integer units in precisely the sense of `Unramified`.

`CentralTests.Signs` assumes that every element of this row's test group is
$1$ or the constant tuple $-1$. `localization` takes these two tuples to
$1$ and $-1$ in the norm-one torus. The character `correction` descends
$\chi\circ N$ through $y\mapsto y/\sigma y$. If the anti-invariant axis
$b$ has $\operatorname{ord}_v(Nb)$ odd, then
$\chi(Nb)=a$. This proves `correction_restrict` on both elements.
This applies in particular to the finite restriction selected by
`CentralTests.corrected` whenever the sign and order hypotheses hold.

## Counting occurrences

For a proposed determinant character $\eta$, `planePair` has entries
$\chi$ and $\chi\eta$. Their product is $\eta$ for $a^2=1$. The first is
unramified, and the second is unramified exactly when $\eta$ is. Thus for
a family of such pairs `planePairs_sparse` gives at most one ramified
occurrence at $v$ if at most one determinant ramifies there. The two entries
are counted even if they are equal. In a split inverse pair, ramification of
one entry forces ramification of the other. `unramified_of_split_sparse`
therefore forces the split pair to be unramified under the same bound.

The field, norm, sign subgroup and odd order are hypotheses. The coordinate
calculation does not assert that the pair is the localization of an
automorphic representation. Identifying the local transfer, extending
the torus character globally and checking `Setting.realizesTests` are
separate requirements of the prescription.
