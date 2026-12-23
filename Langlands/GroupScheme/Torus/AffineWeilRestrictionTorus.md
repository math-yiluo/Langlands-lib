# Weil restriction of a torus along a finite separable extension

`Langlands.GroupScheme.AffineWeil.isTorus_restriction k K T hT` proves that the Weil restriction
of a torus is a torus. Here `K/k` is a finite separable field extension and `T` is a group scheme
over `K` that is a torus (`IsTorus T`), with affine total space and locally of finite type. The
conclusion is `IsTorus (AffineWeil.groupScheme k K T)`, where
`AffineWeil.groupScheme k K T` is the Library's Weil restriction $\operatorname{Res}_{K/k}T$
(module `Langlands.GroupScheme.AffineWeilRestriction`).

## Mathematical content

This is a standard fact about restriction of scalars. Over an algebraically closed field
$\Omega \supseteq k$ the algebra $K \otimes_k \Omega$ is the product of copies of $\Omega$
indexed by the $k$-embeddings $\tau : K \to \Omega$. So
$(\operatorname{Res}_{K/k}T)_\Omega$ is the product of the base changes $T \times_{K,\tau} \Omega$.
Each factor is a torus over $\Omega$. A finite product of tori is a torus, and a group over $k$
whose base change to a field extension is a torus is itself a torus.

## The Lean proof

Let $\Omega$ be `AlgebraicClosure k`. Every minimal polynomial of an element of $K$ splits over
$\Omega$ (`IsAlgClosed.splits`), so `AffineWeil.embeddingProductIso k K Ω hsplit T` (module
`Langlands.GroupScheme.AffineWeilEmbeddingProduct`) applies. It is an isomorphism from the base
change of `groupScheme k K T` along `Spec Ω → Spec k` to
`GroupScheme.pi (fun τ : K →ₐ[k] Ω => (GroupScheme.baseChange (Spec.map (CommRingCat.ofHom τ.toRingHom))).obj T)`.

- Each factor is a torus: with the algebra structure on $\Omega$ given by $\tau$, this is
  `IsTorus.baseChange` (module `Langlands.GroupScheme.Torus.BaseChange`).
- The finite product is a torus by `IsTorus.pi` (module `Langlands.GroupScheme.Torus.Products`).
- `IsTorus.of_iso` moves this to the base change of the Weil restriction, and
  `IsTorus.of_baseChange` descends it from $\Omega$ to $k$.
