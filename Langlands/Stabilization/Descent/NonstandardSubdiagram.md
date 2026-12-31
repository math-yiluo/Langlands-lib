# Induction bounds under restriction of the simple diagram

`NonstandardSubdiagramStatement` isolates a numerical step in the use of
induction for the simply connected covers of proper Levi subgroups in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.9.5, p. 929. It uses the component costs from vol. 1, III.6.1,
p. 376, and the ordering in vol. 2, VI.5.8, pp. 703–704.

Let $e:I\hookrightarrow J$ be an injection of finite types and let $b,c$
be rational scales on $I,J$ with $c(e(x))=q b(x)$ for some $q>0$. Suppose
$c$ has one of the five profiles in `NonstandardBound`. Then
$$
  \operatorname{cost}(b)\leq \operatorname{cost}(c).
$$
Equality holds exactly when $e$ is onto or $c$ is constant. This assertion
uses only the scale multiplicities. In particular, no adjacency condition on
the injection is needed.

For two nonstandard triples $T,U$ over the same field,
`Bound.Restriction T U proper` requires such an embedding of each component
of the second diagram of $T$ into some component of the second diagram of
$U$. The positive factor can depend on the component. Where the source
scales vary, the number of Galois translates of the source component must
be at most that of its target. If `proper` holds, each such embedding must
also omit a vertex.

With `proper` set to `False` this gives $N(T)\leq N(U)$ for the component
formula `inductionBound`. With `proper` set to `True` and $N(U)>0$ it gives
$N(T)<N(U)$. The requirement on omitted vertices matters when there are
several components. Deleting one component could leave another attaining
the original maximum. The construction of the embeddings and verification
of the orbit condition for a given Levi are separate geometric inputs.
