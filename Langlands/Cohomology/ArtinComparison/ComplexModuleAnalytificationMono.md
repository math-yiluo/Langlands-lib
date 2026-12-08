# Analytification of modules preserves monomorphisms

For a complex scheme `X` (an object of `Over (Spec ℂ)`), `complexModuleAnalytification X`
sends an algebraic module `F` on `X` to its analytification `Fᵃⁿ`: the pullback of `F` along
the ringed-space map from the complex points `X(ℂ)`, with their sheaf of holomorphic
functions `complexHolomorphicRings X`, to `X`.

`ComplexModuleAnalytificationPreservesMonoStatement` asserts that when `X` is reduced and
locally of finite type over `ℂ`, this functor preserves monomorphisms. The statement covers
all modules, not only coherent ones. This file states the assertion and does not prove it.

## Source

J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
1–42, literature ID `serre-1956-gaga`. Printed page `p` is PDF page `p + 1`.

- n° 6, Proposition 3 (printed p. 9) and its Corollaire 1 (printed p. 11): for a point `x`
  of an algebraic variety `X`, the map from the algebraic local ring `𝒪_x` to the ring
  `ℋ_x` of germs of holomorphic functions induces an isomorphism of completions, so the
  pair `(𝒪_x, ℋ_x)` is flat and `ℋ_x` is a flat `𝒪_x`-module.
- n° 9, Définition 2 and Proposition 10 a) (printed pp. 16–17): the analytic sheaf associated
  with an algebraic sheaf `F` is `ℋ ⊗_{𝒪'} F'`, where `F'` is the inverse image of `F` on
  `Xʰ`; the functor `F ↦ Fʰ` is exact. The proof applies Corollaire 1 stalkwise, and it uses
  no coherence hypothesis.

Serre's algebraic varieties are reduced and of finite type over `ℂ`. Flatness of the local
rings is local on `X`, so the assertion extends to reduced schemes locally of finite type.
The reduced hypothesis matches the analytic model: `complexHolomorphicRings X` is the sheaf
of holomorphic functions on `X(ℂ)`, which is the analytic structure sheaf only when `X` is
reduced. For non-reduced `X` the map from `𝒪_{X,x}` factors through its reduction, and
flatness fails.

Since `complexModuleAnalytification X` is a pullback functor, it is a left adjoint and
preserves epimorphisms and cokernels. The statement supplies the remaining half of
exactness. With it, analytification of modules is exact on reduced complex schemes locally
of finite type.
