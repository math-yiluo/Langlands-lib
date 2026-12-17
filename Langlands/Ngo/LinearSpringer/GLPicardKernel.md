# The kernel for the spectral order and its normalization

`Langlands.Ngo.LinearSpringer.glPicardKernel_of` specializes the general
[change of model theorem](../../GroupScheme/Loop/PicardKernel.md) to the
unit groups of a spectral order and its normalization. It derives
[`GLPicardKernelStatement`](GLPicardKernelStatement.md) from
`Langlands.GroupScheme.Loop.PicardKernelStatement`,
[`SpectralOrderStatement`](SpectralOrder.md),
[`SpectralNormalizationStatement`](SpectralNormalization.md) and
[`UnitsLieColengthStatement`](UnitsLieColengthStatement.md).

## Applying the general theorem

Write \(O=K[[t]]\), \(B=O[x]/(P)\) and \(B^\flat\) for the normalization.
For the given bases `b`, `b'`, take the unit group schemes \(J,J^\flat\)
and their homomorphism

```lean
FiniteFreeAlgebraUnits.map b b' (orderToNormalization P hP)
```

The algebras are commutative, so the instances in
`Langlands.GroupScheme.FiniteFreeAlgebraUnitsCommutative` give commutativity
of the group schemes. The instance `groupScheme_isAffineHom_of` in
`Langlands.GroupScheme.Lie.FiniteFreeAlgebraUnitsLie` gives affineness.
The statement supplies smoothness for both groups.

The two spectral hypotheses give the generic isomorphism through
[`isIso_baseChange_unitsMap`](UnitsGenericIso.md). Indeed, tensoring the
inclusion \(B\to B^\flat\) with \(K((t))\) preserves injectivity by
flatness. It gives a surjection because \(t^N B^\flat\subseteq B\) for
some \(N\) and \(t\) becomes invertible.

Apply `PicardKernelStatement` with this isomorphism, the given `PicardLaw`
`L`, the natural transformation `p` and its `IsLoopMap` proof. Retain the
resulting group scheme \(Q\), its commutativity, affineness and local finite
type, and its `KernelPresentation L p Q`. Affineness gives quasi-compactness,
so the structure morphism is of finite type.

## Computing the dimension

The general theorem gives \(\dim Q=\) `lieColength f` for the unit group
map \(f\). By definition this colength is the \(O\)-length of the quotient
of \(\operatorname{Lie}J^\flat\) by the image of `Lie.targetMapLinear f O`.
The second part of `UnitsLieColengthStatement`, evaluated at `b` and `b'`,
gives finite length and the equality of that length with
\(\delta=\dim_K(B^\flat/B)\). The proof uses this equality in `ℕ∞` and
applies `congrArg` to the coercion into `WithBot ℕ∞`, the codomain of
`topologicalKrullDim`.
