# Coherence of the direct image along a projective closed immersion

`projectiveClosedSubschemeDirectImageCoherent` proves coherence of the
extension by zero of a finite locally free holomorphic module on a reduced
closed subscheme of complex projective space. This is the finite locally free
case of the extension by zero used in n° 15 of *Géométrie algébrique et
géométrie analytique*.
[Serre's paper](https://numdam.org/articles/10.5802/aif.59/)

The proof applies
`projectiveClosedSubschemeDirectImageCoherent_of_oka_of_vanishingGerms` to
`projectiveSpaceHolomorphicStructureCoherent` and `closedImmersionVanishingGerms`.
The reduction uses the vanishing-germ result to identify the pushforward of
the holomorphic unit on the closed subscheme with the analytification of
the pushforward of its algebraic unit. The algebraic quotient has a finite
type kernel. Analytification preserves finite type and cokernels, so the
analytic kernel is the image of the analytified algebraic kernel and has
finite type.
Oka coherence makes that kernel coherent as a submodule of the holomorphic
unit and gives coherence of the quotient. A local trivialization of the
finite locally free module identifies its direct image locally with a
finite sum of copies of this coherent quotient. On the open complement of
the closed image the direct image is zero. Coherence follows on the ambient
space by locality.
