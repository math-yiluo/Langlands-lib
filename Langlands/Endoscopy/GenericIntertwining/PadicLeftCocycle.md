# Normalized left translation with p-adic local factors

`PadicLeftCocycleStatement` is a conditional version of the left
translation step of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Appendix A.6, proof of Lemma A.6.1, pp. 151–156
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
It uses `LeftCocycleFromFactors` with the following local data.

## Normalizations and indices

The local field in the formula is $E$, an intermediate field in the
common closure over a p-adic field $F$. Fix a reciprocity family, an
assignment satisfying `IsSystem`, an additive character $\psi$, a
self-dual measure $\mu$, a geometric Frobenius lift and a Weil element
$w$ mapping to $-1$ under reciprocity. All weights and reduced roots in
`PadicLift.Family` use the first Levi's indexing. Each of its two paths
has three positive systems, with inversion sets for the first step, the
second step pulled back by the first, and the composite. A returning
index has signs $+,-,+$.

For each dual weight $\beta$ take a Weil–Deligne pair $A_\beta$ with
continuous Weil representation. Require an equivalence of pairs
$A_\beta^\vee\simeq A_{-\beta}$ for returning weights. The factor of a
weight is `conditionalEpsilonValue` at $1/2$ with the chosen Frobenius
and measure, including the monodromy correction.

For each reduced root, `RootData` gives one of two field configurations.
Write $\lambda(L/E)$ for `extensionLambda` with the self-dual measure on
$L$ for $\psi\circ\operatorname{Tr}_{L/E}$ supplied by `FieldData`.
Write $P_L$ for the class of the induction of the trivial Weil line
from $L$ to $E$.

* In the special linear case the root factor is $\lambda(L/E)$ and the
  pinned class is $P_L$.
* In the unitary case take $E\subseteq L\subseteq K$ with a continuous
  nontrivial quadratic character $\eta$ of $W_L$ of kernel $W_K$. The
  factor is $\lambda(K/E)^2\lambda(L/E)^{-1}$. The pinned class is
  $P_L+S+S$, where $S$ is the class induced from $\eta$. This includes
  the double root as in the rank-one calculation on pp. 155–156.

Opposite returning roots have identical field data. The scalar for an
inversion step is the product of its weight factors divided by the
product of its reduced-root factors. Denote the three resulting units
by $\kappa_1,\kappa_2,\kappa_{21}$.

## Action and lattice hypotheses

`PadicLift.Action` gives an injection $j:X\to T$ of additive groups,
modeling the split central lattice in the absolute cocharacter lattice.
It supplies a finite set of absolute coroots whose sum is $j(x)$ and a
restriction to returning dual weights. For each returning $\beta$ the
sum over the exact fibre is $j(x_\beta)$. Exact fibres distinguish
$\beta$ and $2\beta$ when both are weights.

Take a torus evaluation $t:T\to\mathbb C^\times$ and continuous pinned
Weil representations $P_\beta$. On a returning weight space the action
$A_\beta(w)$ is assumed to be $m_\beta$ times $P_\beta(w)$ transported
by a linear isomorphism. In some ordered basis indexed by the coroots in
the fibre, $m_\beta$ is upper triangular with diagonal entries $t(\alpha)$.
A family of virtual Weil classes indexed by pairs $(\beta,a)$ has row
sums $[P_\beta]$ and column sums the pinned classes of the reduced
roots. Both sums use only returning indices. These are inputs describing
the two decompositions of the pinned action.

## Conclusion and scope

Take three full Levi lifts forming a `LiftProduct` $q$ and three
auxiliary parabolics transported by those lifts. Suppose that a map
$e:X\to M$ to the source Levi satisfies $q.z^{-1}=e(x)$ and $e(x)^2=1$.
Assume the inducing representation has $\pi(e(y))=t(j(y))\,\mathrm{id}$
for all $y$. Then `q.LeftCocycle` holds for the three scalars above on
normalized induced sections. The transport of the second operator and
the target identification are those in `LeftNormalized`.

The statement leaves the construction of these data from the classical
Levi, parameter and lifts as separate input. In particular one must
identify the actual adjoint epsilon factors with the indicated products,
justify transport to the first indices, and supply the central action.
It makes no claim about regularity of common-Levi integral operators.
