# A tame representative on roots and rational characters

In `Langlands.Endoscopy.Weighted.Facet`, `facetTameRepresentative` proves
[`FacetTameRepresentativeStatement`](FacetPositionDescentInputs.md).
Write $p=\mathrm{ringChar}(k)$ and $X=D.X$. A rational number is *tame* here
if it belongs to $\mathbb Z_{(p)}$, so its denominator is prime to $p$.
Under `WaldspurgerGood N p` and $\operatorname{rank} X\le N$, let $w$ be a
position on $X$ that is tame on the roots indexed by $R$ and on
the image $\Xi$ of `LeviHeight.restrict C.p C.L`. We construct a position
$u$ that is tame on all of $X$ and agrees with $w$ on both families.

## Saturation of the restricted characters

`restrict_saturated` proves that $nx\in\Xi$ for $x\in X$ and $n>0$ implies
$x\in\Xi$. Let $M$ be the connected reductive group of the chart, $T$ its
torus, and $K$ a separable closure of $F$. The inclusion of $T$ is a closed
subgroup inclusion by descent from $K$, and `IsMaximalTorus.of_baseChange`
gives maximality over $F$.

Apply `cocenterQuotientExistence` to the derived subgroup of $M$. It gives
a quotient $q:M\to Q$ by this subgroup, with $Q$ a torus split over $K$.
The induced map $f:T_K\to Q_K$ is surjective on cocharacter lattices.
By `Cocenter.characterRestrict_surjective`, every rational character of $M$
comes from one of $Q$. Under the identification `L.weight` of $X$ with
$X^*(T_K)$, `baseChange_comp` thus identifies the given multiple with
$$
nx=f^*(\chi_K)
$$
for a character $\chi$ of $Q$ defined over $F$.

Both split tori have perfect lattice pairings. By
`characterLattice.mem_range_precompose_iff`, the image of $f^*$ is the
annihilator of the kernel on cocharacters. Since the pairings take values
in $\mathbb Z$, vanishing on this kernel for $nx$ implies vanishing for $x$.
Write $x=f^*\psi$. Surjectivity on cocharacters also gives injectivity of
$f^*$, so $n\psi=\chi_K$. Each Galois automorphism fixes $n\psi$, and
perfectness of the pairing on $Q_K$ lets us cancel $n$. The invariant
character $\psi$ therefore descends by `galoisInvariantLattices`. Pulling
its descent back along $q$ gives a rational character restricting to $x$.

## Tameness on the lattice in the joint span

Let $V$ be the rational span of the roots indexed by $R$ in $X_{\mathbb Q}$,
and let $Z$ be the rational span of $\Xi$. In `tame_extension`, `select_roots`
chooses an independent family $\alpha_{i_t}$ spanning $V$. For any
$x\in X$ with image in $V+Z$, write
$$
x=\sum_t c_t\alpha_{i_t}+z,\qquad z\in Z.
$$
By `LeviHeight.restrict_coroot`, $Z$ pairs to zero with every coroot of the
chart. Thus for each such coroot $\alpha_j^\vee$,
$$
\sum_t c_t\langle\alpha_{i_t},\alpha_j^\vee\rangle
=\langle x,\alpha_j^\vee\rangle\in\mathbb Z.
$$

The proof applies `datum_tests` to `C.p.toSplitPinning.rootDatum`.
The chart coordinates identify its roots and pairings with exactly those
used in this calculation and preserve the rank bound. To apply the first
prime test in `WaldspurgerGood`, `datum_tests` transports the datum to
finite indices and standard lattices using a basis and its dual.
`linearIndependent_corootValues` supplies independence of the pairing
vectors from independence of the chosen roots. The displayed integrality
then gives $p\nmid\operatorname{den}(c_t)$ for every $t$.

Put $m=\prod_t\operatorname{den}(c_t)$. It is positive and prime to $p$.
The lattice element
$$
y=mx-\sum_t(mc_t)\alpha_{i_t}
$$
has image $mz\in Z$. By induction on rational linear combinations,
`clear_relations` clears denominators to show that some positive multiple
of $y$ lies in $\Xi$. Saturation gives $y\in\Xi$ itself. Consequently
$$
w(x)=\sum_t c_t w(\alpha_{i_t})+m^{-1}w(y)
$$
is tame by the denominator lemmas in [FacetVertex](FacetVertex.md).

## Extension to all of the lattice

`extend_tame` uses the projection argument of
[FacetVertexProof](FacetVertexProof.md) with $S=V+Z$. The map
$X\to X_{\mathbb Q}/S$ has finitely generated torsion-free image, hence
free image over $\mathbb Z$. For the surjection $a$ onto that image choose
a section $s$. Then $\pi=1-sa$ takes $X$ into the lattice over $S$ and
fixes every element of that lattice. The position $u=w\circ\pi$ is tame
everywhere and agrees with $w$ on the roots in $R$ and on $\Xi$.
