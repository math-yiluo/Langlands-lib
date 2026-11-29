# The normalized local Haar measures at a split place form a split product

Module `Langlands.BaseChange.SplitPlaceNormalizedHaar`, namespace `Langlands.BaseChange`. It
states `SplitPlaceNormalizedHaarStatement.{u}` and proves it as `splitPlaceNormalizedHaar`.

## Statement

The data are:

- number fields `K L : Type u` in one universe, with `L` an algebra over `K` that is
  finite-dimensional over `K` (`FiniteDimensional K L`);
- a finite place `p` of `K`, with completion `K_p = p.adicCompletion K`, and natural numbers
  `n` and `l`;
- an enumeration `ι : Fin l ≃ FinitePlacesAbove L p` of the places of `L` above `p` and an
  isomorphism of `K_p`-algebras `Θ : K_p ⊗_K L ≃ K_p^l` (`K_p^l = Fin l → K_p`) such that, for
  every `y` and `i`, the `ι i`-component of `finiteTensorMap p y` is the image of the
  coordinate `Θ y i` under the completed inclusion `K_p → L_{ι i}`.

The ring `K_p ⊗_K L` carries its module topology over `K_p`, and the groups `GL_n(K_p)`,
`GL_n(K_p ⊗_K L)` and `GL_n(K_p^l)` carry the Borel σ-algebras of their topologies.

The two measures are those of the module `Langlands.TraceFormula.CyclicTraceLocalHaar`:

- `TraceFormula.finiteIntegralHaar K n p` is the Haar measure on `GL_n(K_p)` for which
  `GL_n` of the integers of `K_p` (`FiniteAdelicGL.localIntegral K n p`) has mass one;
- `TraceFormula.finiteWeilProductHaar K L n p` is the measure on `GL_n(K_p ⊗_K L)` whose image
  under the completion chart `TraceFormula.finiteTensorGLCoordinates K L p n`,
  `g ↦ (g_w)_w` with `g_w` the image of `g` under the `w`-component of `finiteTensorMap p`, is
  the product over the places `w` above `p` of the measures `finiteIntegralHaar L n w`.

The statement is: for every measure `μE` on `GL_n(K_p ⊗_K L)` with
`μE = TraceFormula.finiteWeilProductHaar K L n p`,

1. `μE` is a Haar measure, and
2. the pushforward of `μE` by the matrix map of `Θ` is a split product Haar measure for
   `finiteIntegralHaar K n p`:

   ```lean
   IsSplitProductHaar (TraceFormula.finiteIntegralHaar K n p)
     (Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE)
   ```

   That is (`IsSplitProductHaar`, module `Langlands.BaseChange.SplitPlace`), for every family
   `ψ` of `l` Schwartz–Bruhat functions on `GL_n(K_p)`, the integral of the split tensor
   `splitTensor ψ` on `GL_n(K_p^l)` for the pushed-forward measure is the product of the
   integrals of the `ψ i` for `finiteIntegralHaar K n p`.

The measure enters as a variable `μE` with an equality hypothesis. The module
`Langlands.TraceFormula.CyclicTraceLocalHaar` defines `finiteWeilProductHaar` on `GL_n` of
`TraceFormula.LocalBaseChangeAlgebra K L (Sum.inr p)`, which is `K_p ⊗_K L` with its module
topology by definition; the variable fixes the Borel σ-algebra of the statement as the one for
which `μE` is a measure. A use of the statement takes
`μE = TraceFormula.finiteWeilProductHaar K L n p` with the proof `rfl`.

The statement assumes nothing on `L/K` at `p` beyond the existence of the coordinates
`(ι, Θ)`. Such coordinates exist at a place where `L/K` is cyclic-shift split
(`SplitPlaceCompletionCoordinatesStatement`, module
`Langlands.BaseChange.SplitPlaceCompletionCoordinates`). With this statement, the hypothesis
on the measures in `SplitPlaceAuxiliaryTestsStatement` (module
`Langlands.BaseChange.SplitPlaceAuxiliaryTests`) and in `SplitPlaceUpperTraceStatement`
(module `Langlands.BaseChange.SplitPlaceUpperTrace`) holds for the two normalized measures.

## Sources

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1, §5, printed pp. 48–49: at a place that is not inert the group is
`G(E) = G(E₁) × ⋯ × G(E₁)`, and the computation of the twisted orbital integral of a tensor
test (after (5.2), printed p. 49) integrates over the factors with the Haar measure of
`G(E₁)` on each, so the measure on `G(E)` is the product measure. Henniart–Lemaire,
*Changement de base et induction automorphe pour GL_n en caractéristique non nulle* (2011),
II.2.15, writes this normalization as `dg_E = (dg)^d`. The statement is a derived form for the
two normalized local measures of the Library: the measure of `GL_n(K_p ⊗_K L)` is defined
through the actual completions `L_w`, and the statement compares it with the product measure
in the split coordinates `K_p^l`.

## Proof

By `TraceFormula.finiteWeilProductHaar_map`, the image of `finiteWeilProductHaar K L n p`
under `finiteTensorGLCoordinates K L p n` is the product of the measures
`finiteIntegralHaar L n w`, and by `TraceFormula.finiteWeilMatrixCoordinates_apply` this chart
is `g ↦ (g_w)_w`. Each `finiteIntegralHaar L n w` is by definition
`RankinSelberg.normalizedCompactOpenHaar` of `FiniteAdelicGL.localIntegral L n w`. This is the
hypothesis of `isSplitProductHaar_normalizedCompactOpenHaar` (module
`Langlands.BaseChange.SplitPlaceAuxiliaryTests`), whose conclusion is the second clause: in
completion coordinates each completed inclusion `K_p → L_w` is a homeomorphic isomorphism that
carries the normalized measure of `GL_n(K_p)` to that of `GL_n(L_w)`, and a split tensor read
through `Θ` is the product of its transported factors at the places above `p`. The first
clause is the instance `TraceFormula.finiteWeilProductHaar_isHaar`.
