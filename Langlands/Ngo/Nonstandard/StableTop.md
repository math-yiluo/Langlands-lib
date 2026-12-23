# The stable top sheaf and the trace of a component orbit

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 6.5.1, identifies the stable top sheaf with the constant sheaf. This is used in Theorem 7.8.3. The following argument isolates the algebra of the component quotient, after identifying the ordinary top with the top of the Picard open and trivializing the Tate twist on the geometric base.

Let $T$ have an action of a finite group $\Gamma$. `HasOrbitTrace` requires a map $e:L\to T$ whose translates jointly generate $T$ and a trace $t:T\to L$ sending each translate back to the identity. Here joint generation means that two maps out of $T$ agreeing on all translates coincide. `HasOrbitTrace.of_quotient` obtains these conditions from an epimorphism out of the coproduct of copies of $L$ indexed by $\Gamma$, with equivariance on the identity copy and the usual augmentation.

Write $q=\sum_g g e$. The composite $q t$ is the norm on $T$, since the two maps agree on every translate of $e$ by reindexing the sum. The map $q$ is invariant by the same argument. On the universal invariant subobject $i:B\to T$, the norm is multiplication by $|\Gamma|$. Thus $q$ factors as $i q'$ with

$$
q' t i=|\Gamma|\,1_B,\qquad t i q'=|\Gamma|\,1_L.
$$

In a balanced preadditive category where both multiples are invertible, `HasOrbitTrace.isIso_trace` deduces that $t i$ is monic and epic, hence an isomorphism.

`stableTopConstant` applies this argument to the [trivial-character piece](../Support/SameCharacterSupport.md) of an ordinary cohomology sheaf, in particular degree $2d$. For $L$ the regular module of the coefficient sheaf, both multiples are invertible by the equivalence with rational adic sheaves. The stable sheaf is therefore isomorphic to the constant rank-one sheaf and is locally free. This implication assumes the orbit and trace data. It does not construct the Picard open or the geometric trace map.
