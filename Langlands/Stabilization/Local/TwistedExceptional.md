# Pinned exceptional classes and reindexing the local test conditions

The domain in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.4.4, pp. 974–975, depends on the particular triplets
of vol. 1, III.6.2, pp. 379–382. The types come from III.6.1(2)–(5),
p. 376. We use the following pinned coordinates for that list.

`Pin X` includes a descended maximal torus and a geometric pinning with
Galois-compatible simple-root vectors and root maps. For a rational
twisted point $\eta$, `FixedPin` requires the base change of
$\operatorname{Ad}(\eta)$ itself to be the pinned lift of a based
root-datum automorphism. `thetaF X` consists of the semisimple points
admitting such a pinning. The existence is over all compatible pinnings.

`Special t` requires a simply connected semisimple group, trivial Weil
class, and a rational semisimple point with such a pinning whose diagram
has one of the following forms on each block.

| Cartan type | Order of the diagram action |
| --- | --- |
| $D_m$, $m\ge4$ | 2 |
| $A_{2n-1}$, $n\ge2$ | 2 |
| $E_6$ | 2 |
| $D_4$ | 3 |

The $A_3$ row includes the rank-three case of III.6.2 arising from
III.6.1(2). `Blocks` labels the simple roots by pairs $(i,u)$ with
$i$ in a nonempty finite transitive Galois set. The Cartan pairing is
block diagonal. Galois changes $i$ and preserves $u$, and the twist acts
by the same permutation of $u$ in every block. These are the coordinates
obtained by indexing the factors of a restriction of scalars of a split
group by the embeddings of the extension. The definition uses the pinned
diagram description directly. The statement does not prove a classification
theorem for forms of groups.

Let $q$ be any map from rational twisted points to a topological space.
For a particular triplet the exceptional labels form $q(\Theta_F)$.
Otherwise their set is empty. `tests t q` uses `Epsilon.tests00` to
require vanishing in the local orbital test quotient at each such label.
The local kernel at $z$ consists of tests whose regular orbital values
vanish for all regular points with label in some neighbourhood of $z$.
`SeparatesTheta` requires that for semisimple $s$ and $\eta\in\Theta_F$,
$q(s)=q(\eta)$ exactly when $s$ and $\eta$ are geometrically conjugate.
The connectedness in III.6.2(2), p. 380, motivates this class criterion.

`TwistedExceptionalStatement` uses `Epsilon.ExceptionalStatement` to give
the full compact invariant quotient outside the list. On the list,
`SeparatesTheta` lets us reindex the annihilation conditions by all such
$s$. Each `Weighted.supportedOn` at the singleton $\{q(s)\}$ here is the
dual of the corresponding local quotient, viewed on the ambient tests.

Class separation alone gives no geometric support theorem. For example,
with discrete labels a label missed by the regular points has zero local
dual. To interpret the condition of VIII.4.4 using actual distributions
over the semisimple class, including unipotent parts, one needs a support
comparison. The approach of `GeometricTransfer.SemisimpleSupport` uses a
continuous invariant `OrbitParameter` with Hausdorff zero-dimensional
range, Jordan decomposition and `OrbitRepresentatives` for the fibres.
These hypotheses allow comparison with `sourceOver`. Class separation
then identifies the exceptional semisimple fibres.
