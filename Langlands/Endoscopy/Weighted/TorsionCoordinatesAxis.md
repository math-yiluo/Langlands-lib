# Coordinates on the points of a torus and its centralizer

This module supplies the lemmas used to build the adjoint coordinates in
[`TorsionCoordinatesStatement`](TorsionCoordinates.md). Throughout, $F$ is a
field, $\bar F$ its separable closure, $\Gamma=\operatorname{Gal}(\bar F/F)$,
and $T$ a commutative $F$-group scheme. Its geometric characters
`characterLattice` are those of the base change $T_{\bar F}$.

## Character values

- `value T χ : T(\bar F) →* \bar F^×` evaluates a geometric character
  $\chi$ at a $\bar F$-point. It is `Lie.characterValue` after the
  identification `Lie.affineBaseChangeEquiv` of $T(\bar F)$ with the
  $\bar F$-points of $T_{\bar F}$ (`value_apply`).
- `value_action` proves the Galois equivariance formula $({}^\sigma\chi)(\sigma x)=
  \sigma(\chi(x))$, where ${}^\sigma\chi$ is
  `characterLattice.galoisRepresentation`. It is deduced from
  `EquivariantCharacterValueDescent.characterValue_inverseConjugate`.

## Prescribed values

- `unitsDivisible` proves that in characteristic zero $\bar F^\times$ is divisible,
  because every unit has an $n$-th root in the separably closed field
  $\bar F$ (`IsSepClosed.exists_pow_nat_eq`). A negative exponent is handled
  by inverting.
- Suppose $F$ has characteristic zero, $T_{\bar F}$ is a split torus and
  $R$ is a $\mathbb Z$-linearly independent set of characters.
  `exists_value_eq` shows that any prescribed
  values $w\colon R\to\bar F^\times$ are attained at one point $b\in T(\bar
  F)$. Independence makes $\mathbb Z^{(R)}\to X^*(T)$ injective. Since
  $\bar F^\times$ is divisible, hence injective by Baer's criterion
  (`Module.Baer.of_divisible`), the homomorphism $\mathbb
  Z^{(R)}\to\bar F^\times$ given by $w$ extends to $X^*(T)$. A homomorphism
  $X^*(T)\to\bar F^\times$ is the character evaluation at a point of the
  split torus (`EquivariantCharacterValueDescent.exists_characterValue_eq`).

## Orbit coordinates

`exists_orbitCoordinates` assumes that $F$ has characteristic zero, $T$ is
of multiplicative type and $T_{\bar F}$ is split. Let $R$ be a finite, $\Gamma$-stable, linearly independent
set of characters. The theorem gives a finite index type $I$ with finite
extensions $L_i\subset\bar F$ of $F$ and homomorphisms

$$
 c_i\colon T(\bar F)\to\texttt{RootOrbitUnits}\ F\ L_i\ \bar F
$$

that are $\Gamma$-equivariant and jointly surjective. Moreover, $c_i(b)=1$
for all $i$ exactly when $\chi(b)=1$ for all $\chi\in R$.

The construction follows the usual description of an induced torus. $I$ is
the set of $\Gamma$-orbits in $R$. For each orbit choose a member $r_i$. Its
stabilizer is open (`characterLattice.absoluteCharacterStabilizer_isOpen`), and
$L_i$ is its fixed field `AbsoluteGalois.orbitField`.
`AbsoluteGalois.orbitFieldEmbeddingEquiv` identifies the $F$-embeddings
$L_i\to\bar F$ with the orbit of $r_i$. The degree $[L_i:F]$ is the orbit's
size (`AbsoluteGalois.finrank_orbitField`), which is finite. The
coordinate of $c_i(b)$ at an embedding is the value of the corresponding
character at $b$. Equivariance follows from `value_action` and
`AbsoluteGalois.orbitFieldEmbeddingEquiv_comp`. Surjectivity is
`exists_value_eq` with the values read off from the target coordinates.
The kernel statement holds because every member of $R$ occurs as a
coordinate.

## The centralizer of a maximal torus

Let $H$ be connected reductive over $F$ of characteristic zero and
$s\colon S\to H$ a maximal torus. `mem_range_of_forall_commute` shows that a point $a\in
H(\bar F)$ that commutes with $s(S(\bar F))$ lies in $s(S(\bar F))$. Over
$\bar F$, $s_{\bar F}$ is a maximal torus (`maximalTorusBaseChange`).
The proof checks that conjugation by $a$ fixes $s_{\bar F}$ on rational points with
`hom_ext_rationalPoints`, as $S_{\bar F}$ is smooth, hence reduced. So $a$ lies
in the centralizer (`mem_torusCentralizer_base_iff`).
`maximalTorusCentralizer` identifies this centralizer with $S_{\bar F}$
itself.

## Points killed by the simple roots

Let $d$ be Galois pinning data of an affine $F$-group $G$ with torus
$T_d$, and let $b\in T_d(\bar F)$ satisfy $\chi(b)=1$ for every simple root
$\chi$ of the base. `commute_of_simpleRoots` shows that the image of $b$ in $G(\bar F)$ commutes with all of
$G(\bar F)$. The point characters of $b$
(`characterLattice.pointCharacters`) form a homomorphism on characters. It is
trivial on simple roots, hence on their $\mathbb Z$-span (induction on the
span), hence on all roots. Indeed, every root lies in the integral span of the base
(`root_mem_span_int`), and `d.isRootDatum` identifies the roots of the datum
with the roots of the inclusion over $\bar F$. `splitRootKernelCenter` then puts the image of $b$ in the
centre of $G_{\bar F}$. The identification of points uses
`TorsionCoordinatesConjugator.affineBaseChangeEquiv_map`.
