# Products of the prescribed representatives in faithful coordinates

`Langlands.Endoscopy.ClassicalTits.productLaw` proves
[`ProductStatement`](TitsProduct.md). Fix the data of that statement: fields
$F\to K$ with $\operatorname{char}K=0$, a group $G$ with a `Frame` $A$,
standard Levi data $L,M,N$, a source parabolic $D$, a realization
$h$ of the split central cocharacters of $L$ in $D.M$, and relative maps
$a$ from $L$ to $M$ and $b$ from $M$ to $N$. Write $N(w)$ for
`matrix k K w` and $x(t)$ for `Frame.eval h x t`.

The proof combines two published identities. The matrix identity
[`matrixProduct`](TitsMatrixProof.md) gives

$$N(b)\,N(a)=N(ba)\cdot\mathrm{torus}(D_{a,b})(-1),$$

where $D_{a,b}$ is `defect k a b`, the sum of the positive absolute coroots
$r$ with $ar<0$ and $b(ar)>0$. The lattice identity
[`centralLattice`](TitsCentralLatticeProof.md) shows that $D_{a,b}$ lies in
`L.splitCenter`, so it is an index of the realization $h$. Both apply
because relativity includes validity of $a$ and $b$, $L$ is standard by
the definition of `Frame.Realizes`, and $M,N$ are standard by hypothesis.

## Closure of the allowed full range

For the first clause, `Frame.Allows.comp` shows that the allowed signed
permutations are closed under composition. In type D with `both` false,
the number of flips of $ba$ is congruent modulo two to the sum of those of
$a$ and $b$ (`flips_comp_parity`, which sums the flip bits in
$\mathbb Z/2$ and reindexes the bits of $b$ by the permutation of $a$).
Hence `Signed.even_flips_comp`: two even counts give an even count.

`Levi.FullRelative.comp` composes full transport. Relativity composes by
`Levi.Relative.comp`, and equality of the `extended` bits is transitive.
When $L$ is extended, so is $M$, and the last index is fixed by the
permutations of $a$ and of $b$, hence by that of $ba$, which is their
composite.

## The value at minus one

Let $x$ be $D_{a,b}$ viewed in `L.splitCenter`. By `Frame.represents_eval`,
the split matrix of $x(t)$ is the diagonal torus with exponents $D_{a,b}$
evaluated at the image of $t$ in $K$. The image of $-1\in F^\times$ is
$-1\in K^\times$, so $x(-1)$ has the matrix $\mathrm{torus}(D_{a,b})(-1)$
(`Frame.read_eval_neg_one`). Since $x$ is a homomorphism,
$x(-1)^2=x((-1)^2)=x(1)=1$ (`Frame.eval_neg_one_sq`). The realization
also asserts that $x(-1)$ is in the center of all of $D.M$.

## The raw product

Let $g,f,j\in G$ have the matrices $N(a),N(b),N(ba)$. Because the
coordinates are multiplicative,

$$A(fg)=N(b)\,N(a)=N(ba)\cdot\mathrm{torus}(D_{a,b})(-1)=A(j\,x(-1)).$$

Injectivity of the coordinates gives $fg=j\,x(-1)$. Together with the
previous section this proves the second clause. It uses only the
prescribed matrices, not any transport property of $g,f,j$.

## Products of lifts

For lifts $u$ of $D$ to $E$, $v$ of $E$ to $H$ and $w$ of $D$ to $H$ with
these matrices, the raw product gives $v\,u=w\,x(-1)$ for the
representatives. Set $z=x(-1)^{-1}\in D.M$. It is central, since the center
is a subgroup, and $w=v\,u\,z$. This is the
`GenericIntertwining.LiftProduct` of the `Correction`, with
`sum_eq` by definition of $x$, `inv_eq` by $(x(-1)^{-1})^{-1}=x(-1)$ and
`square` by $z^2=(x(-1)^2)^{-1}=1$.

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`,
§1.7, Lemma 1.7.1, and Appendix A.6, p. 153. The proof is the formal
combination recorded on the page of [`ProductStatement`](TitsProduct.md):
the matrix identity, the integral lattice calculation and the faithfulness
and realization hypotheses of the frame. It makes no geometric verification
of these hypotheses for a particular group.

## Axioms

`productLaw` depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
