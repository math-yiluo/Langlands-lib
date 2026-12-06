# Proper GAGA for holomorphic frames and sections

This module states the two parts of proper GAGA for locally free sheaves on
a smooth proper complex scheme `R` in terms of frames and transition
matrices. It also defines the analytification of regular functions that
these statements use.

## Analytification of regular functions

`complexAnalytification Y U` is the ring homomorphism from the regular
functions `Γ(Y.left, U)` on an algebraic open `U` to the holomorphic
functions on its complex locus `complexZariskiOpen Y U`. It sends `a` to
the function `y ↦ complexLocalValue Y U a y`, the value of `a` at the
complex point `y`, which is holomorphic by
`isComplexAnalyticAt_complexLocalValue`. The ring axioms come from
`complexSectionEvaluate_apply`, which identifies this value with
evaluation of `a` at the closed point given by `y`.
`complexAnalytification_apply` records the value at a point.

## Frames and algebraic frame atlases

Let `s : complexHolomorphicSheaf R ⟶ A` make a sheaf of commutative rings
`A` on `complexPoints R` an algebra over the scalar holomorphic sheaf.

- `IsAnalyticAlgebraFrame s e` says that a finite family `e` of sections
  of `A` over an open `V` is a frame: for every open `W ⊆ V`, the map
  `analyticSectionLinearCombination s i e`, which sends a family of `d`
  holomorphic functions on `W` to the corresponding combination of the
  restrictions of `e` to `W`, is bijective.
- `AlgebraicFrameAtlas s` consists of affine opens `opens a` of `R.left`
  covering it, a frame `frame a` of `A` on the complex locus of each
  `opens a`, and matrices `transition a b` of regular functions on
  `opens a ⊓ opens b`. On the complex locus of `opens a ⊓ opens b`, the
  `k`-th section of `frame b` is the combination of `frame a` whose
  coefficients are the analytifications of the `k`-th column of
  `transition a b` (`frame_eq`).

An algebraic frame atlas exists when `A` is, as a module over the scalar
holomorphic sheaf, isomorphic to the analytification `F^an` of a locally
free algebraic module `F`. A trivialization of `F` on an affine open gives
a frame of `F^an` there, and the transition matrices of two
trivializations are regular.

## Cocycles and compatible holomorphic families

- `regularMatrixRestrict h M` restricts each entry of a matrix of regular
  functions on `U` to a smaller open `V`.
- `IsRegularMatrixCocycle U g` says that matrices `g a b` of regular
  functions on `U a ⊓ U b` satisfy `g a a = 1` and, after restriction to
  `U a ⊓ U b ⊓ U c`, `g a b * g b c = g a c`.
- `IsHolomorphicCocycleSection R U g v` says that families `v a` of
  holomorphic functions on the complex loci of the `U a` satisfy
  `v a = g a b * v b` on the complex locus of `U a ⊓ U b`. Here `g a b`
  acts through its analytification and both families are restricted.

## The two statements

`ProperAnalyticAlgebraFrameAtlasStatement` says that if `R` is smooth and
proper over `ℂ`, then every `A` with `IsFiniteLocallyFreeAnalyticAlgebra s`
has an algebraic frame atlas. This is the essential surjectivity part of
proper GAGA for locally free sheaves. The derivation from the literature
is as follows. By SGA 1, Exposé XII, Théorème 4.4 (printed p. 249),
analytification is an equivalence from coherent modules on a proper
complex scheme to coherent analytic modules. So the locally free analytic
module `A` is isomorphic to `F^an` for some coherent `F`. The proof of
Proposition 1.3.1 (printed p. 241) uses that `O_{X,x} → O_{X^an,x}` is
faithfully flat at each closed point. Since `F_x ⊗ O_{X^an,x}` is free of
finite rank, `F_x` is flat and finitely presented, hence free. The free
locus of `F` is open and contains every closed point, so it is all of the
Jacobson scheme `R.left`. Trivializations of `F` on affine opens covering
`R.left` give the atlas. The multiplication of `A` plays no role here.

`ProperAlgebraicCocycleSectionsStatement` is the comparison of global
sections in proper GAGA for locally free sheaves. Let `R` be smooth and
proper over `ℂ`, let Zariski opens `U a` cover `R.left`, and let `g a b`
be matrices of regular functions on `U a ⊓ U b`, indexed by finite types
`κ a` and `κ b`, with `IsRegularMatrixCocycle U g`. Let `v a` be
families of holomorphic functions on the complex loci of the `U a`, with
`IsHolomorphicCocycleSection R U g v`. Then there are regular functions
`w a k` on `U a` with analytifications `v a k`. To derive this, note that the cocycle glues the free modules
`O^{κ a}` on the `U a` to a locally free module `F` with transition
matrices `g a b`. This uses `g a b * g b a = g a a = 1`, so the transition
matrices are invertible. The families `v a` are the coordinates of a
global section of `F^an`. By SGA 1, Exposé XII, Corollaire 4.3 (printed
p. 249) with `p = 0`, the map `H^0(X, F) → H^0(X^an, F^an)` is an
isomorphism for coherent `F` on a proper complex scheme `X`. So this
section is the analytification of a regular section of `F`, whose
coordinates on `U a` are the required `w a`.

In both statements smoothness of `R` is not needed for the literature
results. It ensures that the holomorphic functions of
`complexHolomorphicSections` are the holomorphic functions of the complex
manifold `R(ℂ)`.

The registered source is `sga1-arxiv-math-0206203v2`, SHA256
`8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`.
