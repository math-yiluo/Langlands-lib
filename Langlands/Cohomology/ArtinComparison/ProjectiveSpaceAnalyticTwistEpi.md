# Analytic direct images of high twists of an epimorphism on relative projective space

Let `Y` be a complex scheme (an object of `Over (Spec ℂ)`) that is affine, reduced and
locally of finite type over `ℂ`, and let `π : ℙⁿ_Y ⟶ Y` be the projection
`complexProjectiveSpaceProjection n Y` from relative projective space
`complexProjectiveSpace n Y`. For an algebraic module `M` on `ℙⁿ_Y` and `k : ℤ`, write
`M(k)` for `(twistFunctor (projectiveSpaceTwistingSheaf n Y.left) k).obj M`, the tensor
product of `M` with the `k`-th tensor power of the hyperplane sheaf `𝒪(1)`.

`ProjectiveSpaceAnalyticTwistEpiStatement` asserts the following. Let `p : G ⟶ F` be an
epimorphism of coherent modules on `ℙⁿ_Y`. Then there is `k₀ : ℤ` such that for every
`k ≥ k₀` the morphism `πᵃⁿ_* (p(k)ᵃⁿ) : πᵃⁿ_* (G(k)ᵃⁿ) ⟶ πᵃⁿ_* (F(k)ᵃⁿ)` of sheaves of
holomorphic modules on `Y(ℂ)` is an epimorphism. Here `ᵃⁿ` is
`complexModuleAnalytification (complexProjectiveSpace n Y)` and `πᵃⁿ_*` is
`complexModulePushforward (complexProjectiveSpaceProjection n Y)`. This file states the
assertion and does not prove it.

## Mathematical origin

The statement contains no cohomology, but its proof in the literature runs through the first
analytic higher direct image. Let `K` be the kernel of `p`; it is coherent. Twisting by the
invertible module `𝒪(k)` is exact, and analytification is exact on the reduced scheme `ℙⁿ_Y`
(Serre, GAGA, n° 9, Proposition 10 a)). This gives an exact sequence
`0 ⟶ K(k)ᵃⁿ ⟶ G(k)ᵃⁿ ⟶ F(k)ᵃⁿ ⟶ 0` of analytic sheaves on `ℙⁿ_Y(ℂ)`. Its long exact sequence
of direct images along `πᵃⁿ` shows that `πᵃⁿ_* (p(k)ᵃⁿ)` is an epimorphism once
`R¹πᵃⁿ_* (K(k)ᵃⁿ) = 0`. By SGA 1, Exposé XII, Théorème 4.2 in degree one,
`R¹πᵃⁿ_* (K(k)ᵃⁿ)` is the analytification of `R¹π_* (K(k))`. Since `Y` is affine,
`R¹π_* (K(k))` is the sheaf associated with `H¹(ℙⁿ_Y, K(k))`, and this group vanishes for
all large `k` by Serre vanishing on `ℙⁿ_Y` over the affine Noetherian base `Y`
([Stacks, Tag 02O1]).

The statement is the input of this kind needed to deduce degree-zero relative GAGA for
`π` (`ProjectiveSpaceModuleDirectImageComparisonStatement`) for coherent modules from the
case of the twists `𝒪(d)`.

## Sources

- A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  §4, Théorème 4.2 (printed p. 248, PDF p. 264), literature ID `sga1-arxiv-math-0206203v2`.
- J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
  n° 9, Proposition 10 a) (printed p. 17), literature ID `serre-1956-gaga`.
- The Stacks Project, Tag 02O1 (relative Serre vanishing over an affine Noetherian base).
