# Generation at a stalk by sections of a twist on complex projective space

`ProjectiveSpaceAnalyticStalkGenerationStatement` concerns a coherent module `F` over the
holomorphic structure sheaf of the complex points of `ℙⁿ_ℂ`. For every such point `x`, it
asserts that there exist natural numbers `m` and `r` and a morphism
`(𝒪(−m)^r)^an ⟶ F` whose map on the stalk at `x` is surjective. The parameter `m` may depend
on `x`. The algebraic source is `complexProjectiveTwistSum n (−m) r`, the finite coproduct
of the indicated tensor power of `projectiveSpaceTwistingSheaf`.

The statement is the pointwise consequence of Serre's Lemme 8. Choose a large nonnegative
`m` and a finite family of global sections of `F(m)` generating the stalk at `x`. Such a
finite family exists because the coherent sheaf is of finite type. Each section corresponds
to a morphism `𝒪(−m)^an ⟶ F` by the inverse tensor equivalence for the line bundle
`𝒪(m)^an`. Taking the family of morphisms together gives the stated surjectivity at `x`.
The pointwise condition suffices for the compactness argument at the start of n° 17.

## Source

J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
n° 16, Lemme 8 (printed pp. 24–27, PDF pp. 25–28) and the first paragraph of n° 17
(printed p. 27, PDF p. 28). Literature ID `serre-1956-gaga`, SHA-256
`9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`.
