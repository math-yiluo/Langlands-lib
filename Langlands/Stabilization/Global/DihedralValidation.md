# A single signed test for the split dihedral comparison

`DihedralValidationStatement` compares Arthur, *The Endoscopic
Classification of Representations*, §3.3, p. 143, (3.3.9)–(3.3.10),
with Labesse and Langlands, *L-indistinguishability for SL(2)*, pp. 762,
766, 773–775, Proposition 6.7. The normalization is split type (a),
determinant subgroup $\{1\}$ and index one. For a tuple $b$ let
$\epsilon_b$ be the product of the prescribed local signs, with omitted
signs $+1$. The predicted discrete multiplicity is
$(1+\epsilon_b)/2$. The single-test criterion below is a deduction from
the class comparison and the two possible signs.

## Forms and hypotheses

`ValidationLemmas` collects the named results on the quadratic fibre,
separation of the local actions, the spherical tensor product, counting
copies and recovery of the stable and transferred weights by reflection.
These are premises. At a quasisplit component of an ordinary diagram
with its inputs and radius $t\geq0$, the conclusion first supplies the
level and class expansions of the invariant form $I$, the stable
residual form $W$ and the lower stable forms $T$. It gives the class
identity for $I-W$ with the identity quotient on unramified classes.

Fix an admissible level $S$, a split $\mathrm{SL}_2$ class $c$ and a
`Pair` of distinct inverse character classes of the norm-one torus of a
quadratic field, above $c$. The additional hypotheses are as follows.

* `Pair.Realized` requires the quadratic coordinates of `DihedralFibre`,
  with the chosen datum active and its field equal to the specified
  quadratic field. There are continuous Galois realizations over a common
  topological coefficient field embedded in $\mathbb C$, for the given
  inverse pair and every contributing class above $c$. Compatibility is
  at geometric Frobenius outside finitely many places.
* Use the ordinary fixed-radius expansion at this level with trivial
  height space and empty proper selections over $c$. Assume coverage of
  the discrete fibre, trace class of its operators and the counted
  discrete spectrum of the canonical right action, as in
  `DihedralMultiplicity`.
* The local lists have unitary, pairwise inequivalent representations,
  with trivial test symmetries and the Haar calibration of
  `DihedralProducts`. On each visible isotypic part a local entry occurs
  at each place separately. At one displayed place assume `RealProducts`
  of `DihedralWeights`, including the real self-twist, closure under
  reflection and the geometric conditions on orbital evaluation.

## The comparison

Only the two specified torus classes can contribute and their datum has
coefficient $1/4$. The tuple label is characterized by visibility and
occurrence of its entries on the chosen copy. For each tuple $b$ the
number $m_b$ is the sum of actual multiplicity-space dimensions on its
finite fibre. These are the invariant coefficients on products of local
tests. The statement gives `Pair.Weights`, so for a sign-reversing
involution $r$ the stable and summed torus coefficients are respectively
$(m_b+m_{rb})/2$ and $2(m_b-m_{rb})$. Their combination with weight
$1/4$ recovers $m_b$.

In `Pair.SignedTest` there is one product $u$ at the level with
$\operatorname{tr}\pi_{v,j}(h_v)=\epsilon_{v,j}$ for every local entry.
It admits a match on the chosen torus. For **every** such match $g$,
write $s$ for the sum of the two inverse class evaluations of $T$ on $g$.
With $N$ the number of tuples, the assertion gives

$$
 s=4\sum_b m_b\epsilon_b,\qquad
 \operatorname{Re}s\leq 2\sum_b m_b^2+N.
$$

Equality holds precisely when there is exactly one isotypic part of
multiplicity one over each positive tuple and no part over each negative
tuple. Equivalently, $m_b=(1+\epsilon_b)/2$ for all $b$. This is also
equivalent to stable weights $1/2$ and summed torus weights
$2\epsilon_b$ on **all** products with the matching condition above.
The result gives a test for agreement. It leaves the input realizations
and attainment of the bound for a particular packet open.
