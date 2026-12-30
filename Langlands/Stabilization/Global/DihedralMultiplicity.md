# Isotypic multiplicities in the dihedral comparison

`DihedralMultiplicityStatement` supplies the `PacketTest.Presents` input
of `DihedralComparison` and `DihedralWeights`. The class is taken with
the identity quotient in Arthur, *The Endoscopic Classification of
Representations*, §3.3, p. 143, (3.3.9)–(3.3.10). The ordinary main term
and the proper induced terms use the normalization of `HeckeSplit`.
The use of isotypic multiplicities to expand a discrete trace is the
calculation in §3.4, pp. 151–152. The sign test here specializes to
split type (a) in Labesse and Langlands, *L-indistinguishability for
SL(2)*, pp. 762, 766, 773–775, Proposition 6.7, with determinant subgroup
$\{1\}$ and index one. The result is a deduction which also applies to
other ordinary stages with the displayed hypotheses.

## The discrete fibre

Take the invariant classes `invariantClasses H i t` of a component of
the ordinary diagram at $t\ge 0$. Fix a class $c$ and an admissible
level $S$. Assume the ordinary normalization with trivial height space,
the fixed-radius spectral expansion at that level and empty selections
for all proper regular inducing terms over $c$. The ordinary discrete
model $D$ has `Covers` over $c$ and trace-class fibre operators on all
tests. Assume `CountedDiscreteSpectrum` for the canonical right action
with the smooth structure of the induction data. This gives finite
multiplicity spaces. The parts $a$ range through `D.parts id t c`, the
global isotypic parts selected at some admissible level.

Choose lists of local representations and signs as in `PacketTest`.
Assume the local tests separate the labels. A labelling $l$ assigns
either a tuple $b$ or no label to each part. `CopyProducts` requires
that on every product $u$ of local factors $h$, with unit outside,
the integrated character of one chosen copy of $a$ be
$\prod_v\operatorname{tr}\pi_{v,b_v}(h_v)$ if $l(a)=b$, and zero
for unlabelled parts. This is a factorization and coverage assumption
on individual representations. It prescribes no multiplicities and
does not require the fibres of $l$ to be finite.

## The coefficients

For each tuple $b$ the set of parts labelled by $b$ is finite and
the coefficient is
$$
 m(b)=\sum_{a:\,l(a)=b}\dim_{\mathbb C}\operatorname{multSpace}(a).
$$
These are the unique natural coefficients giving the invariant class
value on every such product as the sum of product traces. There is
no finiteness assertion on the unlabelled parts.

The type (a) formula $m(b)=\mathbf{1}_{\epsilon_b=1}$ for all tuples
is equivalent to `SignRule`. Every tuple with product sign $+1$ labels
exactly one part, whose multiplicity space has dimension one. Every
other tuple labels no part. This is an equivalence for the given lists.
It does not identify the local constituents or assume the sign rule.
