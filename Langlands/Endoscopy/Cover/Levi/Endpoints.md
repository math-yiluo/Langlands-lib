# The two limiting Levi inclusions

`LeviEndpointsStatement` computes the two specializations of Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J.
Math. **148** (2026), Definition 6.4.1 on p. 1283. The root data come from
Lemma 6.1.1 and Definition 6.1.2 on pp. 1277–1278. The formulas use
Remark 3.1.3 on p. 1238, Definition 3.3.2 and gauge changes on p. 1242,
and Definition 3.4.5 on p. 1245 (`kaletha-tori-double-covers-2026`,
SHA-256 `7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

Let $D$ be the indicated torus datum with `D.IsDoubleCover`, Tits
system $P$, gauge $p$ and cocycle $t=P.\mathrm{cocycle}(p)$. Work over
a continuous homomorphism $q:W\to\mathrm{Gal}(K/F)$ with $W$ a
topological group. Taking the identity on the Galois group includes
the Galois form. The statement takes the geometric specializations as
inputs and computes the covers from them.

## A torus as Levi

For $M=S$ the internal roots are empty and the Weyl group of $M$ is
trivial, so the orbit labels are the individual roots of $S$ in $G$.
Take $T=M=M_{\rm ab}$ and use the identity as the quotient. For any
such $D$ projection to the first factor gives the specified topological
isomorphism from the Levi cover to the torus cover. Its inverse is
$x\mapsto(x,p_D(x))$, where $p_D$ is the cover projection. This preserves
the sign.

On the dual side take a `DualExtension` with commutative kernel $B$ and
coefficient action `torusAction F K T`. The centre identification is now
onto $B$. For $z\in\widehat T$, the point $(z,w)$ of the torus pullback
maps to the included image of $z$ times the lifted splitting at $w$ in
`CoveredLGroup A t`. This specifies a unique topological group isomorphism
over $W$. Indeed the action and factor set agree in these coordinates.
Removing the splitting recovers the kernel coordinate continuously by
the two embeddings of the centre into $B$ and $B$ into the extension.

## The whole group as Levi

For $M=G$ there are no complementary roots. Assume `IsEmpty R` on the
abelianization datum. The Tits, gauge and Weil products are empty, so
the cocycle and transitions are trivial, as is the χ-data cochain for
every choice. The signed presentation retains its extra sign. The
relations preserve it because the orbit product is one. For any
quotient morphism $b$ continuous on points the specified isomorphism
is therefore

$$
D.\mathrm{LeviCover}(b)\longrightarrow M(F)\times\mu_2,
\qquad ([y],m)\longmapsto(m,\mathrm{sign}(y)).
$$

The inverse uses the signed lift of $b(m)$ with the given sign and
the unique empty family of orbit coordinates. This identifies the
included signs and sends the canonical lift over the kernel of $b$
to the sign-one section there. For every equivariant coefficient map
$f$, `adjointCocycle f t` is trivial. Forgetting the wrapper of the
twisted extension is then the unique isomorphism with the indicated
underlying values. It preserves the kernel, splitting and projection.
