# Finite vectors of irreducible `L²` subrepresentations as automorphic forms on `GG`

Let `D : CentralSimpleUnitaryData E K A n` be the central simple algebra
data of `Langlands.Shimura.Unitary.CMData`, `C` Harris signature charts for
it, and `GG` the similitude group of the involution `D.rationalInvolution` of
the `ℚ`-algebra `A`. Write `G = D.rationalGroupScheme` for `GG` as a group
scheme over `ℚ`, and `D.AdelicPoints = GG(ℝ) × GG(𝔸_f)`.

The Library's theorem `Langlands.Global.adelicL2FiniteVectorRealization`
(`Langlands.Global.AdelicL2FiniteVectorRealizationStatement`) realizes the
finite vectors of an irreducible closed subrepresentation `V` of
`L²(A_G G(ℚ) \ G(𝔸))` as automorphic functions on the adelic points of a
connected reductive group scheme. This module transports that realization
to the concrete model `D.automorphicForms C`
(`Langlands.Shimura.Unitary.SimilitudeAutomorphicForms`) of automorphic forms
on `GG`, along `D.adelicPointsContinuousEquiv : G(𝔸) ≅ GG(ℝ) × GG(𝔸_f)`
(`Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints`).

## Statements

Throughout, `f` is an element of `FinitePlotSmoothRationalFunctions ℚ G`
(`finitePlotSmoothRationalSubrepresentation`). This is the space of
continuous complex functions on `G(𝔸)` that are left invariant under the
rational points `G(ℚ)` (the ambient space `RationalInvariantFunctions`),
plot-smooth on each archimedean slice, and fixed by some open subgroup of
`G(𝔸_f)` acting by right translation.

* `D.finitePlotSmoothTransport`: the `ℂ`-linear map sending such an `f`
  (continuous, left `G(ℚ)`-invariant, plot-smooth on archimedean slices and
  fixed on the right by an open subgroup of `G(𝔸_f)`) to the function
  `p ↦ f(D.adelicPointsContinuousEquiv⁻¹ p)` on `D.AdelicPoints`
  (evaluation followed by `D.adelicFunctionEquiv`).
  `finitePlotSmoothTransport_apply` unfolds it;
  `finitePlotSmoothTransport_injective` says it is injective.
* `finitePlotSmoothTransport_mem_smoothFunctions`: its values lie in
  `D.smoothFunctions`. `D.finitePlotSmoothToSmooth` is the same map with
  codomain `D.smoothFunctions`, and `finitePlotSmoothToSmooth_coe` unfolds it.
* `adelicSlice_finitePlotSmoothToSmooth`: given a smoothness datum
  `hsmooth : SmoothOfRelativeDimension d G.X.hom`, the adelic slice
  `D.adelicSlice hsmooth y` of the transport of `f` at `y ∈ GG(𝔸_f)` is the
  slice `finitePlotSmoothSlice ℚ G b f` at the transport `b` of `y` to the
  finite adelic points of `G`.
* `ext_adelicSlice`: two elements of `D.smoothFunctions` with the same adelic
  slices at every `y ∈ GG(𝔸_f)` are equal.
* `finitePlotSmoothToSmooth_envelopingAction`: for `u` in the complex
  universal enveloping algebra `D.EnvelopingAlgebra`, the transport
  intertwines the action `actualAdelicEnvelopingAction ℚ G hsmooth` of
  `D.envelopingEquiv C hsmooth u` on finite plot-smooth functions with the
  action `D.envelopingAction C u` on `D.smoothFunctions`.
* `finitePlotSmoothToSmooth_ofInfinite`: for `k ∈ GG(ℝ)`, the transport
  intertwines right translation `finitePlotSmoothRightAction` by the infinite
  adelic point corresponding to `k` with right translation
  `D.realTranslation k` in the archimedean variable.
* `finitePlotSmoothToSmooth_ofFinite`: for `h ∈ GG(𝔸_f)`, the transport
  intertwines right translation by the corresponding finite adelic point
  with `D.finiteTranslation h`.
* `exists_automorphicFormsRealization` (main theorem). Assume
  - `D.IsDivision` and Harris's rank alternative
    `3 ≤ n ∨ ∃ i, i ≠ C.distinguished`;
  - `hG : IsConnectedReductive G` (for instance
    `D.rationalGroupScheme_isConnectedReductive C`);
  - `K₀` is a maximal compact subgroup of `G(𝔸)` whose archimedean part
    `K₀.comap ofInfinite` is `D.infiniteArchimedeanCompact C`, the compact
    part of Kottwitz's `K_∞ = D.archimedeanCentralizer C` read on the
    infinite adelic points
    (`Langlands.Shimura.Unitary.SimilitudeArchimedeanMaximalCompact`, where
    `exists_maximalCompact_archimedeanCompact` gives such a `K₀` under the
    rank alternative);
  - `rho` is a matrix representation of `G` with `IsClosedSubgroup rho`;
  - `hsmooth : SmoothOfRelativeDimension d G.X.hom`;
  - `V` is an irreducible closed subrepresentation
    (`IsIrreducibleSubrepresentation`) of the right regular representation
    `canonicalL2RightAction ℚ G centralSplitTorusCharacter hG` on
    `L²(CanonicalQuotient ℚ G)`.

  Let `W = V ⊓ canonicalL2FiniteSubmodule hG K₀` be the vectors of `V` that
  are finite under the archimedean part of `K₀` and smooth for `G(𝔸_f)`. Then there is an
  injective `ℂ`-linear map `Ψ : W → D.automorphicForms C` such that:
  1. for every `w`, the pullback `Ψ w ∘ D.adelicPointsContinuousEquiv` to
     `G(𝔸)` satisfies `IsAutomorphicFunctionOn` for the rational subgroup,
     `D.infiniteArchimedeanCompact C`, `rho` and the differential commutator
     `adelicDifferentialCommutator_of_smooth ℚ G hsmooth`, and is left
     invariant under `canonicalRationalSubgroup ℚ G` (the group
     `A_G G(ℚ)`);
  2. `w` agrees almost everywhere on the canonical quotient with
     `q ↦ (Ψ w)(D.adelicPointsContinuousEquiv q.out)`;
  3. for `k ∈ D.archimedeanCompact C` and `w ∈ W` there is `y ∈ W` equal in
     `L²` to the right translate of `w` by the infinite adelic point of `k`
     (`canonicalL2BoundedRightAction`) with
     `Ψ y = D.automorphicKAction C k (Ψ w)`;
  4. for every `k ∈ K_∞` and `w` there is `y ∈ W` with
     `Ψ y = D.automorphicKAction C k (Ψ w)`;
  5. for `h ∈ GG(𝔸_f)` and `w` there is `y ∈ W` equal in `L²` to the right
     translate of `w` by the finite adelic point of `h` with
     `Ψ y = D.automorphicFiniteAction C h (Ψ w)`;
  6. for `x` in the complexified Lie algebra `D.complexLieAlgebra` and `w`
     there is `y ∈ W` with `Ψ y = D.automorphicLie C x (Ψ w)`.

  So the image of `Ψ` is stable under `K_∞`, `GG(𝔸_f)` and `𝔤_ℂ`. The
  clauses differ in what they say about `W`. Clauses 3 and 5 identify the
  preimage `y` with the canonical `L²` right translate of `w`, so on these
  operators `Ψ` intertwines right translation on `L²` with the actions on
  `D.automorphicForms C`. Clauses 4 and 6 only assert that the transformed
  form lies in the image of `Ψ`; by injectivity its preimage `y` is unique,
  and this defines actions of `K_∞` and `𝔤_ℂ` on `W` pulled back from the
  image, which `Ψ` intertwines by construction. These two clauses make no
  statement about the corresponding operators on `L²`. Clause 4 concerns all
  of `K_∞`, which is not compact: it contains the positive real scalars,
  which act trivially on the image.

## Proof

**Transport lemmas.** Injectivity composes the injectivity of
`finitePlotSmoothEvaluation` with that of the equivalence
`D.adelicFunctionEquiv`. Smoothness of transports is
`D.adelicFunctionEquiv_mem_smoothFunctions`
(`Langlands.Shimura.Unitary.SimilitudeGroupSchemeAutomorphic`), since the
infinite slices of a finite plot-smooth function are plot-smooth
(`mem_infinitePlotSmoothSubrepresentation`). The slice identity is
`D.adelicFunctionEquiv_slice`. Two smooth functions with equal adelic slices
agree at `(a, y)` by evaluating the slice at `y` at the infinite adelic point
corresponding to `a`.

The enveloping compatibility is checked slice by slice (`ext_adelicSlice`).
The slices of the transport of `actualAdelicEnvelopingAction (envelopingEquiv u) f`
are the slices of that action on `f`
(`finitePlotSmoothSlice_actualEnvelopingAction`). By
`D.adelicSlice_envelopingAction`
(`Langlands.Shimura.Unitary.SimilitudeAdelicEnveloping`), they are the
slices of `D.envelopingAction C u` applied to the transport. The translation
compatibilities follow from the formulas
`adelicPointsContinuousEquiv_symm_mul_ofInfinite` and
`adelicPointsContinuousEquiv_symm_mul_ofFinite` for right multiplication.

**The main theorem.** Let `j : W → FinitePlotSmoothRationalFunctions ℚ G`
be the injective linear map of `adelicL2FiniteVectorRealization`, applied to
`K₀`, `rho`, `hsmooth` and `V`. Its archimedean compact subgroup is
`K₀.comap ofInfinite = D.infiniteArchimedeanCompact C`. For each `w`, the
function `evaluate ℚ G (j w)` is automorphic and left invariant under
`A_G G(ℚ)`. By
`D.adelicFunctionEquiv_mem_automorphicForms_of_isAutomorphicFunctionOn`
(`SimilitudeGroupSchemeAutomorphic`; it uses `D.IsDivision` and the rank
alternative), its transport lies in `D.automorphicForms C`. Define `Ψ` as
`D.finitePlotSmoothTransport ∘ j` with codomain restricted to
`D.automorphicForms C`. It is injective because `j` and the transport are.
Its pullback to `G(𝔸)` is `evaluate ℚ G (j w)`, which gives clauses 1 and 2.

Clauses 3, 5 and 6 are checked after applying the injective map
`D.automorphicToSmooth C`, which intertwines `automorphicKAction`,
`automorphicFiniteAction` and `automorphicLie` with `D.realTranslation`,
`D.finiteTranslation` and `D.smoothLie C`. For clause 3, `k ∈
D.archimedeanCompact C` gives an element of `K₀.comap ofInfinite`. The
compact clause of the realization gives `y` with
`j y = finitePlotSmoothRightAction (ofInfinite k) (j w)`, and
`finitePlotSmoothToSmooth_ofInfinite` turns this into `D.realTranslation k`.
Clause 5 is the same argument with the finite clause and
`finitePlotSmoothToSmooth_ofFinite`. For clause 6, the enveloping clause of
the realization applied to `D.envelopingEquiv C hsmooth (ι x)` gives `y`.
Then `finitePlotSmoothToSmooth_envelopingAction` and `envelopingAction_ι`
identify the result with `D.smoothLie C x`.

For clause 4, write `k = k₀ · D.realScalar t` with
`k₀ ∈ D.archimedeanCompact C` and real `t > 0`
(`exists_archimedeanCompact_mul_realScalar`). Take `y` for `k₀` as in
clause 3. By `realTranslation_eq_of_archimedeanCentralizer` (left invariance
under `A_G G(ℚ)`, using `D.IsDivision`), right translation of the transport
of `j w` by `k₀ · realScalar t` equals right translation by `k₀`.

## Provenance

The module is derived. The realization of the finite vectors of an
irreducible `L²` summand by automorphic forms is the one formalized in
`adelicL2FiniteVectorRealization`, whose Markdown cites Getz–Hahn,
*An Introduction to Automorphic Representations*, (6.24) and the proof of
Theorem 6.6.4. The present module transfers it to the model
`D.automorphicForms C` of automorphic forms on Kottwitz's similitude group.
That model is the Library's adaptation of the finiteness conditions of
Borel–Jacquet, *Automorphic forms and automorphic representations*,
§§4.1–4.2 (smoothness, rational invariance, finiteness under the compact
subgroup, finiteness under the centre of the enveloping algebra), with
Kottwitz's real centralizer `K_∞` in place of a maximal compact subgroup. The
growth condition of Borel–Jacquet is not part of that model; for the image
of `Ψ` it appears in clause 1, through `IsAutomorphicFunctionOn` on the
pullback to `G(𝔸)`.
