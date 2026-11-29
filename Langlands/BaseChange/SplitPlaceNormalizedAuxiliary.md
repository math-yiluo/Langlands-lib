# Auxiliary tests at a split place for the normalized Haar measures

Module `Langlands.BaseChange.SplitPlaceNormalizedAuxiliary`, namespace `Langlands.BaseChange`.
It states `SplitPlaceNormalizedAuxiliaryStatement.{u, uW}` and proves it as
`splitPlaceNormalizedAuxiliary`. The statement has the proposition
`SplitTensorTwistedTraceStatement.{u, u}` (module
`Langlands.BaseChange.SplitTensorTwistedTraceStatement`) as a hypothesis, and its second
clause has `TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u}` (module
`Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishingStatement`) as a further
hypothesis; this module proves neither proposition.

## Statement

The data are:

- number fields `K L : Type u` in one universe, with `L` an algebra over `K` that is
  finite-dimensional over `K` (`FiniteDimensional K L`), and the adele quotient of `L` compact
  (`CompactSpace (AdeleQuotient L)`);
- a finite place `p` of `K`, with completion `K_p = p.adicCompletion K`, an automorphism
  `σ : L ≃ₐ[K] L` and a natural number `m` such that `L/K` is cyclic-shift split of degree
  `m + 1` at `p` (`TraceFormula.IsCyclicShiftSplit K L K_p σ (m + 1)`);
- a natural number `r`, a cuspidal operator realization `T` of `GL_{r+1}` over `L` whose class
  is `σ`-stable (`T.isoClass.IsGaloisStable σ`) and a spectral presentation
  `P : CuspidalSpectralPresentation.{u, uW} T` whose local components `P.localComponent w` at
  all places `w` of `L` above `p` are supercuspidal (`LocalRealization.IsSupercuspidal`);
- the hypothesis `SplitTensorTwistedTraceStatement.{u, u}`;
- a measure `μE` on `GL_{r+1}(K_p ⊗_K L)` that is a Haar measure (an instance argument) and
  satisfies `μE = TraceFormula.finiteWeilProductHaar K L (r + 1) p`.

The ring `K_p ⊗_K L` carries its module topology over `K_p`. The groups `GL_{r+1}(K_p)`,
`GL_{r+1}(K_p ⊗_K L)` and `GL_{r+1}(K_p^{m+1})` (`K_p^{m+1} = Fin (m + 1) → K_p`) carry the
topologies of their coefficient rings and their Borel σ-algebras.

Write `μF = TraceFormula.finiteIntegralHaar K (r + 1) p`, the Haar measure on `GL_{r+1}(K_p)`
for which `GL_{r+1}` of the integers of `K_p` has mass one. The measure
`TraceFormula.finiteWeilProductHaar K L (r + 1) p` is the measure on `GL_{r+1}(K_p ⊗_K L)`
whose image under the completion chart `g ↦ (g_w)_w` is the product over the places `w` above
`p` of the measures `finiteIntegralHaar L (r + 1) w` (module
`Langlands.TraceFormula.CyclicTraceLocalHaar`). As in `SplitPlaceNormalizedHaarStatement`, the
upper measure enters as a variable with an equality hypothesis, so that it is a measure for
the Borel σ-algebra of the module topology named in the statement; a use of the statement
takes the proof `rfl`.

The conclusion is that there are

- an enumeration `ι : Fin (m + 1) ≃ FinitePlacesAbove L p` of the places above `p` and
- an isomorphism of `K_p`-algebras `Θ : K_p ⊗_K L ≃ K_p^{m+1}`

with the following five properties.

1. For every `y` and `i`, the `ι i`-component of `finiteTensorMap p y` is the image of the
   coordinate `Θ y i` under the completed inclusion `K_p → L_{ι i}`.
2. `Θ((id ⊗ σ) y)` is the cyclic shift `splitCyclicShift K_p (m + 1)` of `Θ y`, for every `y`.
3. The pushforward of `μE` by the matrix map of `Θ` is a split product Haar measure for `μF`:
   `IsSplitProductHaar μF (Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE)`.
4. For every place `w₀` above `p` with `w₀ = ι 0`, the representation
   `π = splitPlaceComponent p P w₀` (the representation of `P.localComponent w₀` read on
   `GL_{r+1}(K_p)` through the completed inclusion `K_p → L_{w₀}`) is supercuspidal
   (`GeneralLinear.IsSupercuspidal`) and irreducible.
5. For every such `w₀` and every admissibility proof `hA` of `π`, the grouped local factor
   `G = splitPlaceGroupedRep p P.localComponent` (the representation `g ↦ ⨂_w Π_w(g_w)` of
   `GL_{r+1}(K_p ⊗_K L)` on the tensor product over the places `w` above `p` of the spaces of
   the `P.localComponent w`, module `Langlands.BaseChange.SplitPlaceUpperTrace`) is admissible
   and irreducible, and both of the following hold.

   - **Cusp-form tests.** There is a matched array `(f, ψ, ψw, φ)` for `μF` and `μE`
     (`IsSplitPlaceMatchedArray p σ ι Θ μF μE f ψ ψw φ`, module
     `Langlands.BaseChange.SplitPlaceAuxiliaryTests`) such that the lower test `f` and the
     transported factor `ψw w₀` have vanishing constant terms (`HasVanishingConstantTerms`),
     `tr π(f) = 1` (`Character.distribution μF π hA f = 1`), and, for every admissibility proof
     `hG` of `G` and every `id ⊗ σ`-intertwiner `A` of `G` (`SigmaIntertwiner`),

     ```lean
     twistedDistribution μE (splitPlaceGroupedRep p P.localComponent) hG A.toLinearMap φ ≠ 0
     ```

   - **Elliptic tests.** If `TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u}`
     holds, there is a matched array `(f, ψ, ψw, φ)` for `μF` and `μE` such that `f` is
     supported in the regular elliptic set (`IsEllipticSupported`), `φ` is supported in the
     `id ⊗ σ`-elliptic set (`IsSigmaEllipticSupported` for `id ⊗ σ` and `m + 1`),
     `tr π(f) ≠ 0`, and the same twisted trace of `φ` on `G` is nonzero for every
     admissibility proof `hG` of `G` and every `id ⊗ σ`-intertwiner `A` of `G`.

In each clause the array is chosen before the intertwiner: one array serves all intertwiners.
A matched array consists of a lower test `f` on `GL_{r+1}(K_p)`, split factors `ψ i` on
`GL_{r+1}(K_p)` with `ψ 0 = f` and ordered convolution `f`, tests `ψw w` on `GL_{r+1}(L_w)` at
the places above `p` with `ψw (ι i)` equal to `ψ i` through the completed inclusion, and an
upper test `φ` on `GL_{r+1}(K_p ⊗_K L)` that is the product of the `ψw w` in the components of
`finiteTensorMap p`, is the split tensor of the `ψ i` in the coordinates `Θ`, and is concordant
with `f` for `id ⊗ σ`, order `m + 1` and the measures `μF`, `μE`.

The first place enters as a variable `w₀` with the hypothesis `w₀ = ι 0`, as in
`SplitPlaceAuxiliaryTestsStatement`.

## Sources

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1. In §5, printed pp. 48–49, the group at a split place is
`G(E) = G(F) × ⋯ × G(F)` with `σ` the cyclic shift, a tensor test matches the convolution of
its factors ((5.1)–(5.2)), and the integral after (5.2) uses the product measure. In §2,
conditions (3′) and (4′) before Lemma 2.5, printed p. 14, the upper test at `v₁` is a tensor
of coefficients of one supercuspidal representation and the upper test at `v₂` is a tensor
whose product of supports lies in the regular elliptic set. In §6.3 the
global test function has, at the split auxiliary places, a coefficient of the supercuspidal
component at `v₁` and a function as in Lemma 2.4 (regular elliptic support) at `v₂` (proof of
Lemma 6.5, printed p. 55); the Shintani identities at the split places are used without proof
(printed p. 56, "obviously true at the split places"); and the `σ`-stable cusp `Π` has
`Π_{v₁} = (π_{v₁})^{⊗ℓ}` supercuspidal and `Π_{v₂} = (π_{v₂})^{⊗ℓ}` (printed p. 57, the
paragraph before (6.5)).

The statement is a derived form of these facts for the normalized local measures of the
Library and the tensor product of the supplied local components of a presentation, with an
arbitrary intertwiner in place of the normalized one of the source: it records that the local
factors of both sides of the comparison at a split auxiliary place are nonzero on one common
pair of tests. It does not compare the local factor at `p` of a global summand with the
tensor product `G`.

## Proof

`splitPlaceNormalizedAuxiliary` combines three results.

`splitPlaceAuxiliaryTests` (module `Langlands.BaseChange.SplitPlaceAuxiliaryTests`) gives the
coordinates `(ι, Θ)` with properties 1 and 2, property 4, and, for every pair of Haar measures
whose pushforward by `Θ` is a split product, a matched array with vanishing constant terms and
`tr π(f) = 1` and, under `TwistedSupercuspidalEllipticNonvanishingStatement`, a matched array
with elliptic supports and `tr π(f) ≠ 0`.

`splitPlaceNormalizedHaar` (module `Langlands.BaseChange.SplitPlaceNormalizedHaar`), applied to
the coordinates `(ι, Θ)` and the hypothesis `μE = finiteWeilProductHaar K L (r + 1) p`, gives
property 3, so the arrays exist for `μF` and `μE`.

Supercuspidal local components are irreducible
(`LocalRealization.isSupercuspidal_iff_representation`), so `splitPlaceUpperTrace` (module
`Langlands.BaseChange.SplitPlaceUpperTrace`) applies at the coordinates `(ι, Θ)` and the first
coordinate, under `SplitTensorTwistedTraceStatement.{u, u}`: `G` is admissible and
irreducible, and for every admissibility proof of `G` and every `id ⊗ σ`-intertwiner `A` there
is `a ≠ 0` with `tr(G(φ) ∘ A) = a · tr π(f)` on every matched array for `μF` and `μE`. On the
first array the right side is `a ≠ 0`; on the second it is the product of two nonzero numbers.
