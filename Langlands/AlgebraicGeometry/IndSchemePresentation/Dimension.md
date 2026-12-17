# Dimension from integral affine tests

Let $F$ be a functor on commutative $k$-algebras with a sequential
ind-scheme presentation $P$. For $x\in F(A)$, `IsMonicFamily x` means
that the maps

$$\operatorname{Hom}_k(A,B)\longrightarrow F(B),\qquad f\longmapsto F(f)(x)$$

are injective for every $B$. In other words, the family defines a
monomorphism from the functor of points of $\operatorname{Spec} A$ to $F$.

`dim_le_iff` proves that $P.\mathrm{dim}\le d$ if and only if
$\dim A\le d$ for every integral domain $A$ admitting such a family.
The dimension bound takes values in `WithBot ℕ∞`, including the empty case.
No finiteness assumption on the stages is required.

* Given a monic family, exhaustiveness supplies a morphism from
  $\operatorname{Spec} A$ to a stage. It is monic on all affine tests by
  naturality, hence monic by covering an arbitrary test by affines.
  A scheme monomorphism is injective on points and continuous, so the
  induced map preserves strict specialization chains. Sobriety identifies
  these chains with chains of irreducible closed subsets. This direction
  applies to any $A$.
* Conversely, the dimension of each stage is computed on its affine open
  cover. Each chart defines a monic family, since the chart is an open
  immersion and each stage maps injectively into the functor. Restriction
  along a ring quotient preserves this property. The dimension of a ring
  is the supremum of the coheights of its primes, which are the dimensions
  of the corresponding domain quotients. The proposed bound therefore
  holds for all charts and then for all stages.

`dim_le_of_injective` proves monotonicity under pointwise injective natural
maps. `dim_eq_of_equiv` and `dim_eq` give invariance under natural
equivalence and independence of the presentation. `ofScheme` gives the
constant presentation of a representable functor, whose dimension is the
topological Krull dimension of the representing scheme.

These general lemmas derive from `IndSchemePresentation` and the open
cover formula `SchemeFiberGeometry.topologicalKrullDim_eq_iSup_openCover`.
They allow one to compare the dimension of an ind-group with that of a
representable kernel as in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §3.8, pp. 48–49.
