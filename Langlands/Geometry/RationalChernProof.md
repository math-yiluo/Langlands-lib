# Additivity and pullback of the rational Kummer class

[`Langlands.Geometry.rationalChern`](RationalChernProof.lean) proves
[`RationalChernStatement`](RationalChern.md). The two identities concern
first Chern classes of line bundles. Their motivation is the use of cup
product with a hyperplane class in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, proof of Proposition 7.5.1, p. 122. The argument here
derives the identities from the pro-étale Kummer boundary and a comparison
of coefficients.

## Extending the class

Fix a prime $\ell$. On a scheme $Z$ assume that `ProEtaleKummer.sequence Z ℓ`
is short exact. Write $R_Z$ for the sheaf of compatible $\ell$-power roots
of unity and $F_Z$ for the free module functor over the condensed
$\overline{\mathbf Q}_\ell$ on the small pro-étale site. For an exact
additive functor $F$ we also write $F(x)$ for `mapSingleArrow` applied to
a derived arrow $x:A\to B[n]$. This includes the comparisons with the
complexes concentrated in degree zero and with the shift by $n$.

Let $c_Z(L):\mathbf Z_Z\to R_Z[2]$ be `ProEtaleChern.chern` and let
$j_Z:F_Z R_Z\to T_Z$ be `toTwist`, where $T_Z$ is `tateTwist Z ℓ 1`.
Then `RationalChern.chern` is
\[
  C_Z(L)=j_Z[2]\circ F_Z(c_Z(L)) : F_Z\mathbf Z_Z\longrightarrow T_Z[2].
\]
By [`ProEtaleChern.additive`](ProEtaleChernProof.md),
$c_Z(L\otimes M)=c_Z(L)+c_Z(M)$. The lemma `transport_add` distributes
$F_Z$ over this sum using additivity of the derived functor and bilinearity
of composition with the comparison maps. Postcomposition with $j_Z[2]$
therefore gives $C_Z(L\otimes M)=C_Z(L)+C_Z(M)$.

## Pullback on the two coefficients

Let $g:X\to Y$ with $Y$ over a field in which $\ell$ is nonzero. Assume
short exactness on both schemes. Write $P$ for pullback on abelian sheaves,
$Q$ for pullback on modules and $e:Q F_Y\simeq F_X P$ for the free module
comparison. The maps $i:P\mathbf Z_Y\to\mathbf Z_X$ and $a:P R_Y\to R_X$
are `pullInt` and `pullRoots`. Since `pullRoots_pr` gives the required
comparison on every finite projection, `ProEtaleChern.naturality` yields
\[
  a[2]\circ P(c_Y(L))=c_X(g^*L)\circ i .
\]

Write $t:Q T_Y\to T_X$ for the forward map of `upperStarTateTwistIso`
at exponent one. The coefficient identity `toTwist_naturality` is
\[
  t\circ Q(j_Y)=j_X\circ F_X(a)\circ e_{R_Y} .
\]
Indeed, [`KummerTate.rational_naturality`](KummerTateProof.md) gives this
identity for `rational` with target the Tate line $U_Z$ (`tateTwistOne`).
The tensor power convention gives $T_Z=\mathbf 1_Z\otimes U_Z$, so $j_Z$
includes the inverse left unitor $U_Z\to\mathbf 1_Z\otimes U_Z$.
The lemma `unitor_square` uses the strong monoidal structure of $Q$ to
move this inverse unitor through pullback. Naturality of the unitor then
moves it past the comparison of Tate lines, giving the identity for $t$.

## Combining the identities

The lemma `transport_square` applies to any shift $n$. At $n=2$, use
`mapSingleArrow_postcompose` and the coefficient identity, then move
$e$ past the derived arrow using `mapSingleArrow_composite` and
`mapSingleArrow_natIso`. This gives
\[
\begin{aligned}
 t[2]\circ Q(C_Y(L))
 &= j_X[2]\circ F_X(a)[2]\circ e_{R_Y}[2]\circ Q F_Y(c_Y(L)) \\
 &= j_X[2]\circ F_X(a)[2]\circ F_X P(c_Y(L))\circ e_{\mathbf Z_Y} \\
 &= C_X(g^*L)\circ F_X(i)\circ e_{\mathbf Z_Y} .
\end{aligned}
\]
The last equality applies $F_X$ to the integral pullback identity using
`mapSingleArrow_postcompose` and `mapSingleArrow_precompose`. The composite
$F_X(i)\circ e_{\mathbf Z_Y}$ is precisely `pullSource ℓ g`.
