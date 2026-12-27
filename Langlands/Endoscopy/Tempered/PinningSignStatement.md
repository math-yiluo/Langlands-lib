# The sign of a rescaling of the rational pinning

`PinningSignStatement` isolates the symmetric-orbit product in the proof
of AGIKMS, Appendix D.3, Lemma D.3.1, pp. 186–187. It combines the change
of splitting with the change of $a$-data of Langlands–Shelstad, Lemma
3.2.C. Here the sign is expressed using $\chi$-data, whose restriction
to the field of an unordered symmetric root pair is the quadratic
character in that product.

Fix a nonarchimedean local field $F$ with separable closure $K$ of
characteristic zero. Let $G$ be a connected reductive affine group scheme
over $F$, with a choice of maximal torus $T$ and affine cover locally of
finite type as in `AlgebraicFundamentalGroup.Choice`. Take a finite Galois
root datum $P$ for $T_K$ in $G_K$. Write $R$ for the roots and fix
$s_T$ on the cocharacter lattice. Assume that the roots in $R_H$ are
exactly those on whose coroots $s_T$ is one, among the roots in $R$.
Take $\chi$-data for $R$.

Let the rational splitting $q$ on the cover be obtained from $d$ by
multiplying the simple vectors by the entries of a Weyl-invariant family
$b$ of root scalars. Suppose $B$ on characters of the preimage torus
agrees with $b$ on the roots transported by every conjugating isomorphism
from the pinned torus of the cover. For $a$-data $A,A'$ assume
$A'_\alpha=A_\alpha B(\pi^*\alpha)$ on $R$, with $\pi$ the map of the
preimage torus to $T$.

Then `aDataChangeFactor` for $A,A'$ is the image of a sign in $\mathbb Z^\times$,
with complex value
$$
  \prod_{O\in (R\setminus R_H)_{\rm sym}/\Gamma}
     \chi_{\alpha_O}\bigl(B(\pi^*\alpha_O)\bigr).
$$
Here $\alpha_O$ is the representative `O.out`. Writing $u$ for this
factor, $v$ satisfies `IsDeltaIValue` for $(q,A)$ exactly when $vu$ does
for $(d,A)$. Both sides use the same $s_T$. This describes the first
factor alone and asserts no unconditional existence of a value.
