# Generic action from the full Levi character identity

`FullClassicalTransferStatement` gives a conditional form of the
generic-action step in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv 2410.13504v3,
Appendix D.2 pp. 181–182. It combines the defining identity of §1.10
p. 30, the product argument of Lemma 6.3.1 pp. 106–107 and Whittaker
normalization as in Theorem 1.8.1(1). The distinction between the
indices of the source and target follows §1.6 pp. 22–23 and Remark
D.2.2 p. 182.

## Inputs

Take a numerical proper Levi with residual group of positive standard
degree. Its GL positions are partitioned into signed cycles of the
specified widths and lengths. A lift on the connected parabolic acts
factorwise in the product chart, with product Haar measure. The
pairwise inequivalent connected inducing classes fixed by this lift
are realized on tensors in that chart.

The hypotheses on these factors are those of `ClassicalTransferStatement`.
In particular, `HasCycleBlock` gives the GL model, its Whittaker line,
the single-block character source and the orbital comparison. The
residual packet is tempered, paired and multiplicity free with injective
pairing and zero Arthur element. Its restriction has a splitting at
every occurrence, with tags onto the fixed classes. The connected
residual labels are computed by restricting the full signs. The statement
uses the component representative, the given coset and Whittaker data,
outer generic detection when the representative is nonidentity,
and one-dimensionality of the nonzero residual Whittaker spaces.
The selected indices `pick` meet each restriction and satisfy the
residual strong generic member property.

The smaller-degree inputs are tempered ECR1, residual tempered ECR2
and the stated tensor relations for allowed match lengths other than
one. Supported residual tests must have matches of length one or an
allowed length. The residual orbital comparisons and the weighted
character formula on the ordered positive and negative pair are given
in the coordinates of `δ`.

The full data are those of `ClassicalLeviComparisonStatement`. The
full automorphism preserves the component sign, has finite order and
induces the given Levi action. The full family is stable under sign
twist, admissible, irreducible and pairwise inequivalent. It carries
extensions `AFull`. Its restriction splittings and the residual
splittings have corresponding indices and the same tags. The full
target factors on tensors with the stated restriction formulas, using
bare packet sums on the residual pair. Full source orbital forms depend
only on the distinguished subgroup. On extended tests the full orbital
forms factor through the product orbital sums with common linear
functionals and source multiplier $u$. For each full match the sum of
twisted characters of `AFull` equals the full target. Assume
$u\prod_i t_i=\mathrm{idx}$, with the residual target index the product
of the two packet indices.

## Conclusions

There exist transports `A` from the twisted connected models to the
original ones. They commute with **every** intertwiner into each
restricted full model in the sense $p A_d=A^{\rm full}_c p$. This
condition determines their linear maps uniquely. They satisfy
`Defines`, the connected character identity with coefficient one on
the weighted target and all source occurrences counted with the
inverse source index.

Given the open-cell, heredity, smoothness, Jacquet value and Whittaker
equation hypotheses in the statement, and the indicated splittings
and admissibility of the selected inductions, one obtains the following
conclusions.

* Standard degree decreases at the residual group and every GL width.
  The transport is a tensor of factor extensions with a scalar assigned
  to the residual slot so that each factor fixes its Whittaker functionals.
  A central change of lift satisfying `Defines` gives the same linear maps.
* The transports preserve all inducing Whittaker functionals and the
  self-maps satisfy `FixesGeneric` on the entire fixed family.
* On the selection the inducing family satisfies `SmoothStrong`. The
  induced maps have scalar diagonal blocks, with exactly one generic
  occurrence. Its scalar is one and its inducing label is trivial.
  Some nonzero test gives operator sum one on this selection.

The separation between the entire family and the selection allows
conjugate generic summands in an orthogonal restriction. This result
requires the stated charts, full lift, transfer inputs and scaling.
It does not assert their existence for every Weyl element.
