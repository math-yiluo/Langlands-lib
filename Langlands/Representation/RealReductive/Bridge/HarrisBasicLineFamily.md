# Basic trace families of the Harris similitude group along a line

Module `Langlands.Representation.RealReductive.Bridge.HarrisBasicLineFamily`.

A `BasicTraceFamily D C χ μ` (module `Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs`)
is a family of traces, entire in a complex parameter, whose values at imaginary parameters are
sums of traces of tempered Harris representations with central character `χ⁻¹`. This module
builds one-dimensional families from basic representations `π_{δ, ν₀ + s α}` of the Harris
similitude group. At an imaginary parameter the constituents are the tempered summands of
`π_{δ,ν}` (the decomposition of basic representations at imaginary parameters, Clozel–Delorme
1990, §5.2), realized as Harris representations. The content is internal to the Library.

The general inputs are hypotheses: `BasicImaginaryTemperedStatement` (`hS83`: at a parameter
imaginary on the vectors of the split part orthogonal to the central split Lie algebra,
`π_{δ,ν}` is a finite orthogonal sum of tempered irreducible representations, with additive
traces) and `InductionBasicStatement` (`hS52`: admissibility of normalized induction and the
compact picture).

## Results

- `hasCentralCharacter_of_linearIsometry R ι hι ω h`: a representation embedded by an
  intertwining isometry `ι` in a representation with central character `ω` has central
  character `ω`.
- `exists_temperedConstituents χ μ hS83 hS52`: let `(P, δ, ν)` be basic data of
  `harrisSimilitude D C` with `ν` imaginary on the vectors of the split part orthogonal (for the
  trace form) to the central split Lie algebra, and let `π_{δ,ν}` have central character `χ⁻¹`.
  Then `π_{δ,ν}` is the orthogonal sum of the images of finitely many intertwining isometric
  embeddings of Harris representations `Q k`, which are tempered for every Haar measure of the
  norm-one group, have central character `χ⁻¹` and carry a character of the positive scalars;
  and if the `Q k` have traces `c k` on a test function, then `π_{δ,ν}` has trace `∑ k, c k` on
  the zero group. Proof: `BasicImaginaryTemperedStatement` gives the tempered summands `τ k`
  with their isometric embeddings `ι k`. Each `τ k` is admissible
  (`isAdmissible_of_linearIsometry`), separable
  (`separableSpace_of_isTopologicallyIrreducible`) and has central character `χ⁻¹`
  (previous item), so `exists_realRepresentation_of_tempered` realizes it as a Harris
  representation `Q k`; the embeddings of the `Q k` are `ι k ∘ (e k)⁻¹`. The trace identity
  is the additivity of traces in `BasicImaginaryTemperedStatement`, transported along the
  realizations.
- `exists_basicTraceFamily_of_line χ μ hS83 hS52`: let `(P, δ, ν₀)` be basic data and `α` a
  direction such that, for every real `t`, the parameter `ν₀ + (t i) α` is imaginary on the
  vectors of the split part orthogonal to the central split Lie algebra and
  `π_{δ, ν₀ + (t i) α}` has central character `χ⁻¹`, and such that the trace of every test
  function on `π_{δ, ν₀ + s α}` is an entire function of `s`. Then there is a basic trace family
  `B` of dimension one whose trace at `s` is the trace on `π_{δ, ν₀ + s α}` and whose
  constituents at `t` are the `Q k` of the previous item for `ν₀ + (t i) α`, realized by
  intertwining isometric embeddings with orthogonal images spanning `π_{δ, ν₀ + (t i) α}`.
  The traces agree by `HasTraceOn.unique`. Moreover the sums of the finite parts of the
  constituents at `t` and at `0` are equivalent under `K∞`
  (`harrisCompactFamilyEquivalent_of_orthogonalEmbeddings`): all `π_{δ, ν₀ + (t i) α}` act on
  one space of the compact picture by the same operators of `K`
  (`ParabolicPair.normalizedInductionParameterEquiv`).
