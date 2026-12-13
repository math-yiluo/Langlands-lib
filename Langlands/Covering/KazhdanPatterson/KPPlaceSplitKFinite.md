# Finite-place expansions of archimedean compact-finite sections

Fix the Hilbert-symbol cover with its rational lift, an Eisenstein character
$\omega$, and a finite place $v$. Write $j_v$ for the embedding of the local
cover, $C$ for `infiniteCompactPreimage` and $\mathcal F$ for
`kpArchimedeanFiniteEisensteinSections`. A section lies in $\mathcal F$ when
its right translates by $C$ span a finite-dimensional space. Take local split
data for which the cover equivalence is a homeomorphism. Let $P$ be local
principal series data with the prescribed coefficient character and central
character agreeing with $\omega$ on the elements mapping into the adelic
power-center preimage.

`exists_sum_kpArchimedeanFiniteEisensteinSections` expresses each nonzero
$f\in\mathcal F$ as a finite sum $\sum_y T_y(x_y)$ with $x_y\in V(P)$.
Each $T_y$ intertwines the local action with right translation through $j_v$
and maps **all** of $V(P)$ into $\mathcal F$. Thus
`kpArchimedeanFiniteEisensteinSections_le_iSup_range` places $\mathcal F$
inside the sum of the ranges of any family containing all such intertwiners.
Zero belongs to this sum automatically. These are derived refinements of the
finite-place expansion in `KPExceptionalLongResidueLocalFactorizationProof`.

## Restricting the change of model

`exists_restrict_finite_rightTranslation` applies to an equivariant linear
isomorphism of function spaces on a group, with translation-stable source.
Surjectivity gives stability of the target and equivariance of the inverse.
Extend the forward linear map to the ambient function space. The orbit span
of the image under a subgroup lies in the linear image of the original orbit
span, by equivariance on the source. Applying the same argument to the inverse
gives an isomorphism of the two finite-vector spaces. It intertwines any
translation that keeps the source vector in the restricted space.

## Replacing the local factor

In the notation of `KPPlaceSplitSections`, write $g=yj(b)$ with $y$ commuting
with the embedded local group. For fixed $x$ and local function $S$, the
operation $L(F)=\operatorname{placeSection}_v(F,x,S)$ is linear in $F$
using the chosen splitting of each $g$. If
$F(ej(z))S(b)=F(e)S(zb)$ for every local central $z$, its value for **any**
such decomposition is $F(yj(x))S(b)$. For $k\in C$, the finite-place
commutation lemma gives $gk=ykj(b)$ and $yk$ still commutes with the local
group. Hence

$$
  L(F)(gk)=F(ykj(x))S(b)=F(yj(x)k)S(b)=L(R_k F)(g).
$$

Thus the orbit span of $L(F)$ lies in the image under $L$ of the orbit span
of $F$. This proves `placeSection_mem_infiniteCompactFinite`.

## Interpolation and transport

In the star model the inducing subgroup is an adelic product of local
maximal abelian subgroups. `exists_sum_rightTranslationIntertwiners_kFinite`
uses the matching local inducing subgroup, character with half-modulus, and
lifted unipotent radical. Local constancy in the finite directions supplies
an open subgroup fixing the section, by continuity of the embedding and the
nonarchimedean group property. The interpolation lemma
`exists_finset_eq_sum_placeSection` then gives the finite sum. For each
principal series vector its scalar function satisfies the central
compatibility identity above. The place intertwiner therefore preserves
compact finiteness. The induced law and intertwining identity follow from
`placeIntertwiner_mem_borelInducedFunctions` and
`placeIntertwiner_representation`.

For nonzero $f$, `exists_kpStarRealization` supplies the model and the
equivariant change of model. Restrict it using the first step. The local data
from the star character have the same central character as $P$, since the
embedded local torus center lies in the power-center preimage. Use the resulting
isomorphism of principal series and `exists_sum_rightTranslationIntertwiners_transport`
to return to $P$ and $\mathcal F$. Translations through $j_v$ preserve
$\mathcal F$ because their projection has trivial infinite component.
