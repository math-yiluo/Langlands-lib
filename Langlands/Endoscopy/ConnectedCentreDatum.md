# A regular embedding on based root data

`ConnectedCentreDatum.auxiliary` is an explicit choice of the auxiliary
based root datum in the setting of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §3.9, pp. 51–53. The
sequence of maximal tori on p. 51 is used to compare cocharacter
coinvariants on p. 52. The paper asks there for a connected-centre
extension with torus quotient. The following construction concerns its
root data, taking a second copy of the original maximal torus for the
torus receiving the centre.

Let $D$ be a finite reduced based root datum, with characters $X$,
cocharacters $Y$ and root lattice $Q$. Consider the character lattice
of the quotient of $T\times T$ by the antidiagonal copy of the centre.
Restriction to that antidiagonal tests whether the two characters agree
in $X/Q$. Accordingly `compatible` consists of pairs $(a,b)$ for which
$a-b\in Q$. The explicit `pullbackEquiv` identifies

$$ X_1=Q\oplus X\longrightarrow X\times_{X/Q}X,
   \qquad(q,x)\longmapsto(q+x,x) . $$

The inverse is $(a,b)\mapsto(a-b,b)$. In these coordinates `restrict`
is projection to the first character $q+x$ in the fibre product, so it
is surjective. The transpose `embed` sends $Y$ injectively to
$Y_1=\operatorname{Hom}(X_1,\mathbb Z)$ by pairing with $q+x$.

The roots are $(\alpha_i,0)$ and the coroots are the images of
$\alpha_i^\vee$ under `embed`. These formulas preserve the pairings,
so the original reflection permutations work for both families.
`hom` packages restriction and its transpose as a root pairing morphism.
Reducedness follows by projecting a linear dependence of two roots to
$X$ and lifting the resulting equality up to sign. For the base, the
original simple indices give linearly independent roots by projection,
and the off-diagonal simple pairings are unchanged. Their coroots span
all coroots by applying `embed` to the original spanning relation. The
simple roots span $Q\times 0$ because the original simple roots span $Q$.
These facts give `base` by `RootPairing.Base.mkOfPairwiseLEZero`.

The full root lattice is therefore the kernel of second projection.
`centreEquiv` identifies its quotient with $X$ and `saturated` supplies
torsion freeness, including when $X/Q$ has torsion. Both original lattices
are taken in the same Lean universe. No realization of the extension as
a reductive group scheme is asserted here.
