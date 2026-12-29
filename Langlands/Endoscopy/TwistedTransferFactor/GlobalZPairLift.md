# Surjectivity on continuous first cohomology for the global auxiliary torus

`Langlands.Endoscopy.TwistedTransferFactor.GlobalZPairLiftStatement` gives the cohomological input to `ZPairMatrixStatement` for a finite algebraic Galois action over a number field.

Let $F$ be a number field and $c$ an arithmetic family of fundamental classes in the sense of `RelativeWeilGroup.IsArithmeticClassFamily`. For any restriction compatibility proof $h$ and system $S$ of Weil maps over $\bar F=\operatorname{AlgebraicClosure}(F)$, take a topological group isomorphism $e:W\to S.\mathrm{WeilGroup}$. The Galois projection on $W$ is `S.toGalois` composed with $e$. In particular the identity isomorphism gives the statement on the absolute Weil group itself.

Let $\sigma:W\to\Gamma$ be a continuous surjection onto a finite discrete group, given by a continuous homomorphism from $\operatorname{Gal}(\bar F/F)$ composed with this projection. Let $M$ be a finite free integral module, and give $C=\operatorname{Hom}(M,\mathbb C^\times)$ the topology of pointwise evaluation. Suppose $\Gamma$ acts continuously on $C$ by automorphisms and for each $\gamma$ there is an additive automorphism $a$ of $M$ with $\gamma x=x\circ a$ for every $x\in C$.

On $V=C^\Gamma$ use the product topology and $(t v)(b)=v(b\sigma(t))$. The orbit inclusion $C\to V$ is $x\mapsto(b\mapsto b\cdot x)$. The quotient has the coordinates `InducedCentre.normalized`, the subgroup $Q$ of functions taking $1$ to $1$ with its subspace topology. The projection and the action on $Q$ are
$$
 \pi(v)(b)=v(b)/(b\cdot v(1)),\qquad t\cdot q=\pi(t\cdot q_{V}),
$$
where $q_V$ denotes the underlying function. The conclusion `InducedCentre.HasLift σ (Points M)` says that every continuous multiplicative one-cocycle $f:W\to Q$ admits a continuous multiplicative one-cocycle $g:W\to V$ and $d\in Q$ such that
$$
 f(t)=\pi(g(t))\,(t\cdot d)/d.
$$
For the application, `zCentreLattice` supplies the two module hypotheses on `ZPair.New (AlgebraicClosure F) z`. The action and its finite Galois factorization still have to be supplied.

## Source and specialization

Kottwitz and Shelstad, *Foundations of twisted endoscopy*, Astérisque 255 (1999), §2.2, Lemma 2.2.A, pp. 21–23, especially the exact sequence of complex tori and surjectivity on p. 23 (`kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`). The cohomological argument there applies to the dual of an exact sequence of tori. Here `ZPairInduction` supplies a particular presentation. The algebraic action makes the orbit map algebraic, evaluation at the identity retracts it as a map of tori, and normalization identifies the quotient with a product of copies of $C$ indexed by the nonidentity elements. The finite action comes from the Galois group, so this is the global case of the surjectivity step, expressed on continuous cocycles. This module states that specialization.
