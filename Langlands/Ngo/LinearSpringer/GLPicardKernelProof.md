# The dimension of the kernel of \(P(J)\to P(J^\flat)\)

In `Langlands.Ngo.LinearSpringer`, the theorem

```lean
theorem glPicardKernel : GLPicardKernelStatement.{u}
```

proves the [kernel formula](GLPicardKernelStatement.md) for the linear case.
Let \(K\) be algebraically closed, \(O=K[[t]]\) and \(P\in O[x]\) monic of
positive degree and separable over \(K((t))\). Choose finite \(O\)-bases of
\(B=O[x]/(P)\) and its normalization \(B^\flat\). Write \(J\) and \(J^\flat\)
for their unit group schemes over \(O\).

For every `PicardLaw` on the framed \(J\)-torsor classes and every natural
map of framed torsor classes compatible with \(J\to J^\flat\) on loops, a
commutative affine group scheme \(Q\) of finite type over \(K\) represents
the kernel. On each commutative \(K\)-algebra its points embed as the fibre
over the trivial framed \(J^\flat\)-torsor. Its Krull dimension is

\[
\dim Q=\delta=\dim_K(B^\flat/B).
\]

## Proof

The proof applies [the reduction `glPicardKernel_of`](GLPicardKernel.md)
to four theorems. [The general theorem `Langlands.GroupScheme.Loop.picardKernel`](../../GroupScheme/Loop/PicardKernelProof.md)
represents the kernel and computes its dimension as the colength of the
map on integral Lie algebras. The results [`spectralOrder`](SpectralOrderProof.md)
and [`spectralNormalization`](SpectralNormalizationProof.md) supply the
hypotheses for the generic isomorphism of the two unit groups. Finally,
[`unitsLieColength`](UnitsLieColengthProof.md) identifies the colength
with Serre's invariant \(\delta\).

## Relation to Ngô

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), §§3.6.1–3.6.3, p. 46, describes the quotient of unit groups
on geometric points and gives the formula for \(\delta\). Lemme 3.8.1,
p. 48, gives the affine kernel of finite type for the map to the Néron
model, and Corollaire 3.8.3, p. 49, computes the local Picard dimension
using the normalized cameral cover. Here the calculation uses the Lie
algebras of the two explicit unit groups. It requires generic separability
and works without the degree bound of §3.6. The discriminant formula of
§3.6.3 is a separate assertion.
