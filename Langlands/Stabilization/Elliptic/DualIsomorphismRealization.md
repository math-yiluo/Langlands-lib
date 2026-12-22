# Realization of isomorphisms of matrix L-groups

## Realization on maximal tori

Let $H$ and $H'$ be group schemes over $\operatorname{Spec}F$ with dual models $M$ and $M'$ ([`DualModel`](DualModel.md)) in matrix L-groups $\mathcal G,\mathcal G'\subset\mathrm{GL}_n(\mathbb C)\times\Gamma$ of the same degree $n$. Here $\Gamma=\mathrm{Gal}(\bar F/F)$. Let $\widehat H'$ be the dual group of $\mathcal G'$. For an $F$-isomorphism $e:H\to H'$ and a matrix $x\in\mathrm{GL}_n(\mathbb C)$, `TorusRealization M M' e x` says the following. For every maximal $F$-torus $T\subset H$ (a `Choice F H`), there are a maximal $F$-torus $T'\subset H'$ and an isomorphism $f:T\to T'$ with $e|_T=f$ on $T$, followed by the inclusion of $T'$. There is also $y\in\widehat H'$ such that for every point $z$ of the complex dual torus of $T'$,
$$y\,x\,M(\hat f(z))\,x^{-1}y^{-1}=M'(z).$$
Here $\hat f$ is the dual pullback along the base change of $f$ to $\bar F$, and $M$, $M'$ denote the dual torus embeddings of the two models. Thus conjugation by $x$ inverts the dual pullback by $e$ on the embedded dual tori, up to conjugation by $\widehat H'$.

`TorusRealization` is the condition on tori in `EllipticTriple.Realizes` (module `Langlands.Stabilization.Elliptic.EllipticTriple`), stated for two dual models rather than two elliptic triples.

## The statement

`DualIsomorphismRealizationStatement` assumes that $F$ is a number field, that $H$ and $H'$ are quasi-split (`IsQuasiSplit`), and that $x$ satisfies
$$(x,1)\,\mathcal G\,(x,1)^{-1}=\mathcal G'.$$
It asserts that there exists an $F$-isomorphism $e:H\to H'$ with `TorusRealization M M' e x`.

## Mathematical origin

The statement is derived from Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), §§7.5–7.6, pp. 630–631. Condition (7.5.1) relates an isomorphism of endoscopic triples to $\widehat H$-conjugacy of the embeddings $\eta$. §7.6 asserts that isomorphisms of triples, modulo inner automorphisms, correspond bijectively to isomorphisms of the endoscopic data modulo $\widehat H_2$. This statement isolates the surjectivity part for the underlying groups.

The intended argument is as follows. Conjugation by $(x,1)$ identifies $\widehat H$ with $\widehat H'$ compatibly with the outer Galois actions, so it induces a $\Gamma$-equivariant isomorphism of the based root data of $H$ and $H'$. For quasi-split groups, choose pinnings defined over $F$. A $\Gamma$-equivariant isomorphism of based root data is then induced by an $F$-isomorphism respecting the pinnings. This uses the structure of the automorphism scheme as an extension of the outer automorphisms by the adjoint group, split by the pinning (Conrad, *Reductive group schemes* (2014), Theorem 7.1.9, p. 245). Two maximal tori correspond under such an isomorphism up to conjugation, and the remaining discrepancy on dual tori is absorbed by $y\in\widehat H'$ (Conrad, Corollary 1.5.3, p. 41).

The module defines `TorusRealization`, states the theorem, and does not prove it.
