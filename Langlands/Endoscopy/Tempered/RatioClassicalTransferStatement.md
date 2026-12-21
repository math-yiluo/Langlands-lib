# Recovering the component indices from the full Levi identity

The defining identity in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, §1.10 p. 30, uses full
character sums. The restriction in §D.2 pp. 181–182 divides source
and target sums by their respective component indices.
`RatioClassicalTransferStatement` gives a criterion for deriving that
relative normalization in the positive residual case.

## Representation and transfer hypotheses

The connected product, packet and induction data are as in
`FullClassicalTransferStatement`. In particular the numerical Levi is
proper with positive residual degree. A signed cycle decomposition
accounts for its GL positions. The connected lift acts factorwise and
its fixed classes have the indicated tensor models. The GL input
`HasCycleBlock` specifies each cycle model and transfer. The residual
input includes tempered packet hypotheses, supported matches of the
specified lengths, a component representative, restriction splittings,
outer detection when needed, and a choice `pick` meeting every restriction
and satisfying residual strong genericity. The lower-degree assumptions
are tempered ECR1, residual tempered ECR2 and the stated tensor relations
for the allowed lengths. The target spectrum includes the ordered
positive and negative residual packets.

On the full source one assumes the finite-order automorphism, the
determinant permutation of inequivalent irreducibles, the splittings
over the connected Levi and the operators `AFull`. The full target
character factors on pure tensors and its restrictions have the
specified individual normalization factors \(t_i\). The product of
the two residual packet indices is \(t_r\). The source index \(s\)
is the kind index of the residual group.

For each selected generic inducing class assume that at least one
occurrence restricting to it has a `FinitePairedAction` realization of
its full operator. This additional hypothesis would follow from an
action of a finite-order lift multiplied by a component character.
The single map in §1.10 and the finite order of its conjugation
automorphism alone do not supply such a realization.

## Orbital hypotheses

The matching relation in the full character identity is equality of
the weighted orbital integrals `S` and `T` for each parameter \(\xi\).
The two `RationalProductCover` inputs compare these forms to connected
product data with the same list of parameters and weights. They
include the Haar and quotient comparisons, conjugacy data and class
assignments described in `FullOrbitSumStatement`. Let \(p_\xi,q_\xi\)
be their respective positive degrees. Assume a common ratio given by
positive integers \(p_0,q_0\) satisfying
\(q_\xi p_0=p_\xi q_0\).

## Conclusions

For the given Jacquet cell, normalized maps, Whittaker equations,
heredity and admissibility hypotheses, one obtains
\[
q_0\prod_i t_i=p_0s,\qquad
q_\xi\prod_i t_i=p_\xi s .
\]
There is a unique connected transport on the fixed classes compatible
with every intertwiner into a full restriction. It obeys the connected
character identity with all restriction multiplicities. The result
includes strict degree bounds, the tensor formula, invariance under the
specified central changes of lift and fixation of all inducing Whittaker
functionals. It gives `FixesGeneric` on the induced family. On the
selected family it gives a diagonal action with scalar one on the
unique generic constituent, trivial label there and a test on which the
operator sum equals one.

This implication is a normalization test. It does not construct the
rational covers or assert the finite-order hypothesis for an arbitrary
paired operator.
