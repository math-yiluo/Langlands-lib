# Finite block comparisons for descent under twisted induction

`DescentFromBlocksStatement` gives a sufficient condition for
`RationalDescentStatement`. The latter expresses descent in
Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§5.4 (iv), pp. 125–126, with the determinant formula of §5.3 (10).
The block comparison below is an internal formulation motivated by the
chamber operators of §2.7. This module states the implication and
specifies its analytic hypothesis.

## One fixed space

Fix the inducing representation, the unitary parameter $s$ and a compact
smooth test $f$. A `RationalChambers.Compression` consists of a level,
a weight block $D$ with regular set $S$, and a linear map $U$ to the
block space $H$. For the inclusion $i$ of $H$ into the compact model,
the twisted integrated action of $f$ must equal $iU$ for every realization
of the prescribed induction. Write $V=Ui$. There are two scalar quantities
$$
  \mathrm{value}=\operatorname{tr}_H(D.\mathrm{weight}(s)V),
  \qquad
  \mathrm{raw}_T(\ell)=\operatorname{tr}_H(M_T(\ell)V).
$$
Here $M$ is `RegularWeight.chamber` for the forward and opposite
intertwiners at $s$, including the half shift. The first expression
uses the pole-free weight of the block even off $S$.

`Compression.Compares` requires $s\in S$. For all chambers $T$
simultaneously near zero, a given scalar family must satisfy
$$
 c_T(\ell)=\sum_i p_i(\ell)
 \left(\prod_{\alpha\in t_i\cap T}
 g_{i,\alpha}(\ell(\alpha_b))\right) l_i(M_T(\ell)).
$$
The sum is finite. Each $p_i$ is continuous at zero and independent of
$T$. Each $t_i$ is a subset of the root set, $\alpha_b$ denotes the
restricted root, and $g_{i,\alpha}$ has value one and derivative zero
at zero. The continuous complex linear forms $l_i$ on endomorphisms
must satisfy $\sum_i p_i(0)l_i(W)=\operatorname{tr}_H(WV)$ for every
$W$. In particular one can use a single trace functional, constant
multiplier one and the empty root product for an exact comparison.
This formulation concerns the chamber functions before division by
their $\theta$ factors.

## Comparison for nested Levi spaces

Write $\tilde N\subset\tilde M\subset\tilde G$ in the order of induction,
with real height spaces $a$ for $\tilde N$ and $b$ for $\tilde M$.
`NestedBlockComparisonStatement` assumes the field, lattice and
unitarity hypotheses of `RationalDescentStatement` and central
admissibility on $\tilde N$. For each tempered $\tau$ and choice of
normalized induction to $\tilde M$ it asks for one tempered family
$\pi(\nu)$ with the specified ordinary twisted traces. For each test
$f$, `DescentGeometry.Blocks` imposes two conditions on this family.

1. On the whole unitary torus for $\tilde N$, the value of a compression
   for $\pi(\nu)$ at parameter zero is a single Laurent fraction in
   $\nu$ whose denominator never vanishes there. The compression may
   depend on $\nu$.
2. On a dense subset of this torus, take one regular compression for
   $\tau$ induced to $\tilde G$ at $\nu$. Its raw family, restricted by
   `inducedFamily` to $b$, must compare to a compression for $\pi(\nu)$
   at zero. For every face with nonzero determinant, the restriction
   $T\mapsto \mathrm{raw}_{S_Z\cup T}$ must compare to a compression
   inside the corresponding intermediate Levi with the normalized
   twisted constant term of $f$. Both comparisons use the same ambient
   raw family at that parameter.

The implication also assumes `CentralVanishingStatement` at both
height universes, `TwistedInductionStatement`,
`RationalWeightedCharacterStatement` and `VirtualWeightedStatement`.
It concludes the common germ assertion and the determinant identity
for all realizing families, including the case of central
nonadmissibility. The comparison and Laurent regularity in the smaller
Levi parameter are substantive hypotheses of this reduction.
