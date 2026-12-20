# Finite representatives in a geometric Lie orbit

`Langlands.Endoscopy.Weighted.regularLieRepresentatives` proves
[`RegularLieRepresentativesStatement`](RegularLieRepresentatives.md).
Given $x\in\mathfrak g(F)$, the family `lieClassPoint K G x` meets each
$G(F)$-orbit of rational vectors conjugate to $x$ over $K$ exactly once.
Its index type is finite under the stated local field and torus hypotheses.

## Descending the representatives

`lieClassPoint_representatives` treats any Galois extension $K/F$ and
any affine group scheme $G$ locally of finite type over $F$. Write $\bar y$
for the extension of a rational vector $y$ to $K$. A transporter $g$ is
a point of $G(K)$ such that $g\cdot\bar x$ is Galois-fixed. Its rational
endpoint $x_g$ satisfies $\overline{x_g}=g\cdot\bar x$ by
[`extend_endpoint`](GeometricLie.md). For each index $c$ let $g_c$ be
`classTransporter` at $c$. Its rational class is $c$ by
[`rationalClass_classTransporter`](../StableOrbit/NormalizedFamily.md).

* **Membership.** The equation for $x_{g_c}$ exhibits $g_c$ as a
  conjugator from $\bar x$ to $\overline{x_{g_c}}$.
* **Coverage.** If $g\cdot\bar x=\bar y$, then $g$ is a transporter,
  since $\bar y$ is fixed. Injectivity of extension via `fixedEquiv`
  gives $x_g=y$. Take $c$ to be the rational class of $g$. Since $g$ and
  $g_c$ have the same class, [`rationalClass_eq_iff`](GeometricLieProof.md)
  gives $m\in G(F)$ with $m\cdot x_{g_c}=x_g=y$.
* **Separation.** If some $m\in G(F)$ carries $x_{g_i}$ to $x_{g_j}$,
  the reverse implication of the same criterion gives equality of the
  classes of $g_j$ and $g_i$, hence $i=j$.

## Finiteness

Now $F$ is a nonarchimedean local field of characteristic zero. Its
algebraic closure $K$ is also a separable closure. The given maximal torus
embedding $j:T\to G$ supplies `IsTorus T.toGrp`, so
[`LocalDuality.torusDuality`](../LocalDuality/TorusDualityProof.md) gives
`TorusDualityAt F K T`, including finiteness of $H^1(F,T)$.

Since $j$ represents the full centralizer of $x$,
[`GeometricLie.weight`](GeometricWeightProof.md) applies. It transports
the stabilizer cocycle $\sigma\mapsto g_c^{-1}\sigma(g_c)$ to $T(K)$
and separates rational classes by its class in $H^1(F,T)$. We use the
finiteness conclusion of its second clause with the duality just obtained.
This gives `Finite (lieClassIndices K G x)` for the same indices used above.

## Relation to weighted descent

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4 (3)–(5),
pp. 153–154, chooses representatives for rational classes in the smaller
Levi and uses the cohomology kernel at a rational base point to compare
class counts. The theorem here supplies the finite family for one group
with a given base point. Existence of a rational point and the comparison
between two Levi groups are separate questions.
The source is `waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`.
