# A uniform centre ideal for the integrated induced action

Module `Langlands.Global.AdelicInducedConvolutionCenterProof`, namespace `Langlands.Global`.

## The theorem

`inducedConvolutionUniformCenterIdeal` proves
`Langlands.Global.InducedConvolutionUniformCenterIdealStatement` (module
`Langlands.Global.AdelicInducedConvolutionFiniteSpanReduction`). Take a connected reductive
affine group `G` over a number field `F`, a parabolic subgroup `p : P ⟶ G` given by a closed
immersion, a geometric unipotent radical `iU : U ⟶ P` and a rational Levi `l : M ⟶ P` with
`IsIso (subgroupMultiplication l iU)`, a maximal compact subgroup `K` of `G(𝔸)` that is an
Iwasawa compact for `p`, a smooth atlas of `G` and its `AdelicDifferentialCommutator`. Let `φ` be
a continuous compactly supported kernel and `v` a smooth function on `G(𝔸)` that is left
invariant under the points of the radical and finite under the ambient enveloping centre. Then
one ideal `J` of the archimedean enveloping centre of `G`, of finite complex codimension, satisfies
the following. For every complex parameter `λ`, every `z ∈ J` and every finite adelic point `b`,
`z` annihilates the infinite slice at `b` of the integrated induced action
`hK.inducedConvolution λ φ v` whenever that slice is plot-smooth. The centre acts by the
unnormalized right differential action `plotSmoothCenterAction`.

## The proof

The proof applies the reduction `inducedConvolutionUniformCenterReduction` (module
`Langlands.Global.AdelicInducedConvolutionCenter`), which proves the statement from two
premises:

- the adjoint invariance of the ambient enveloping centre,
  `AdelicEnvelopingCenterConjugationStatement`, supplied by `adelicEnvelopingCenterConjugation`
  (module `Langlands.Automorphic.GroupSchemeEnvelopingCenterConjugationProof`);
- a linear restriction of plot-smooth functions on `G(F_∞)` to `M(F_∞)` that evaluates along the
  Levi inclusion, together with a map of enveloping centres intertwining the two centre
  actions on functions that are left invariant under the radical points.

For the second premise, the proof specializes `parabolicLeviCenterRestriction` (module
`Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof`) to the translate `a = 1`. It
returns an algebra map `center` from the enveloping centre of `G` to that of `M` with
`infiniteLeviRestriction l 1 (z · f) = center z · infiniteLeviRestriction l 1 f` for every
radical-invariant plot-smooth `f`. The restriction is `infiniteLeviRestriction l 1`. By
definition it sends `f` to `m ↦ f(l(m) · 1)`, so its evaluation formula reduces to evaluation
at `l(m)` by `mul_one`. The finiteness of `center` given by the comparison is not used.

Inside the reduction, right translation and the conjugation invariance extend this comparison
from the identity to every archimedean translate. The ideal produced is the ideal witnessing the
centre finiteness of `v`. Its image under `center` annihilates the Levi slices of `v`, and
`inducedConvolutionLeviAnnihilator` carries this annihilation to the Levi slices of the
integrated action for every parameter. Evaluating the comparison at the Levi identity then gives
the annihilation of the ambient slices. The ideal therefore does not depend on `λ`.

The theorem depends only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Sources

The comparison of the centre of the enveloping algebra of `G` with that of a Levi `M` is the one
used in C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*
(Cambridge University Press, 1995), I.2.17, printed pp. 37–38 (PDF pp. 20–21 of the chapter file
`05.2_pp_18_40_Automorphic_forms_growth_constant_terms.pdf`, SHA-256
`296dcb3e7170bb0c2689cf0c79136a43cd86976df2b4c51f027cf9365f7fe988`), registered as
`moeglin-waldspurger-1995-growth-and-constant-terms` within the chapter collection
`moeglin-waldspurger-1995-spectral-decomposition`. There a homomorphism `𝔷 → 𝔷_M` satisfies
`z.φ = i(z).φ'` with the normalized function `φ'(g) = m_P(g)^{-ρ_P} φ(g)`. The Library's
`parabolicLeviCenterRestriction` is stated for the unnormalized restriction, and the Markdown
of `ParabolicLeviCenterRestrictionStatement` explains how its convention corresponds to the
modulus-twisted one of the source. The uniformity in the parameter is not stated as such in the
source. It follows because the reduction transfers a single Levi operator through the
convolution for all parameters.
