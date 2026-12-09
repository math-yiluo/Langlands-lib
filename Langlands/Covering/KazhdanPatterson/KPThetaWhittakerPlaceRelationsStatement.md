# The relations `(*)` of the coefficient functions at an added place

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceRelationsStatement` states
the relations `(*)` of Kazhdan and Patterson (*Metaplectic forms*, §II.2, p. 119) for the
coefficient functions of the residue `θ` at an added place `v`: the function
`u ↦ c_{S ∪ {v}}(η ι_v(u))` on the local cover at `v` gives a Whittaker functional that vanishes on
the kernel of the local long intertwining integral. The file states the property and does not
prove it. The module `KPThetaWhittakerPlaceCorrectionReduction` proves that this statement and
`KPLocalExceptionalSphericalWhittakerStatement` imply `KPThetaWhittakerPlaceCorrectionStatement`.

## Sources

- Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984):
  - §II.2, p. 118: the composite of the map from the restricted tensor product of the local
    principal series to the sections, the residue map `f₀ ↦ θ(f₀)` and the global Whittaker
    functional is a Whittaker functional that factors through the long intertwining operator
    `I_{w₀}` (compare Theorem II.2.1);
  - §II.2, p. 119: the expansion of this functional in the coefficient functions `c_S`, and the
    relations `(*)` that `c_S` satisfies at every nonarchimedean place `v ∈ S` because the
    functional factors through `I_{w₀}`, written through the simple-reflection coefficients
    `T(s, ·, η, η')` of §I.3;
  - Theorem I.2.9(d) and §I.3, p. 76: given the transformation law of the coefficients, these
    relations are equivalent to the vanishing of `λ(c)` on the kernel of `I_{w₀}`;
  - §I.4, p. 85: the descent of such `λ(c)` to Whittaker functionals `Λ(c)` of the local
    exceptional representation; p. 87: Theorem I.4.2, which uses the coefficients in this form.
- Kazhdan–Patterson, *Corrections to: Metaplectic forms*, Publ. Math. IHÉS 62 (1985), p. 419: the
  relations at an added place are what Theorem I.4.2 needs to give the identity of
  `KPThetaWhittakerPlaceCorrectionStatement`.

## Notation

The notation is that of `KPThetaWhittakerPlaceFibreStatement.md`,
`KPThetaWhittakerPlaceCorrectionStatement.md` and
`KPLocalExceptionalSphericalWhittakerStatement.md`. In particular `ι_v = D.localEmbedding v`,
`H̃_𝔸(S) = kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S`,
`χ_v = kpLocalSphericalCharacter D H hB ω' v`, `ψ_v = ψ ∘ kpAdeleSingle v`, and
`IsKPThetaWhittakerCoefficientAt … S c_S` says that `c_S` is a coefficient function at the finite
set `S` of places.

## `KPThetaWhittakerPlaceRelationsProperties`

The data and hypotheses are those of `KPThetaWhittakerPlaceCorrectionProperties`: an exceptional
quasicharacter `ω` with exponent `l`, root characters `χ i j` with completed L-functions `Λ i j`,
the continued Eisenstein series `Eis` with a residue `θ` (`IsKPExceptionalResidue`), a maximal
abelian family `H`, a character `ω'` with `IsKPStarCharacter` and a continuous nontrivial character
`ψ` of `𝔸_K / K`. The property asserts a finite set `S₀` of places such that for every finite
`S ⊇ S₀`, every place `v ∉ S`, every coefficient function `c'` at `S ∪ {v}` (`insert v S`, formed
with classical decidable equality of places), every `μv` with `IsKPPlaceHaar v μv` and every
`η ∈ H̃_𝔸(S)`,

`IsKPLocalLongKernelCoefficient D hA v μv ψ_v (H v) χ_v (fun u => c'(η ι_v(u)))`:

for every `φ ∈ kpLocalInducedFunctions D hA v (H v) χ_v` on which
`kpLocalLongIntertwiningIntegral D hA v μv φ` vanishes identically,
`∑ᶠ_x c'(η ι_v(u_x)) J_v(φ)(u_x) = 0`, the sum over the right cosets `x` of `H v` in `H̃_v` with
representatives `u_x = Quotient.out x`, and `J_v = kpLocalJacquetIntegral D hA v μv ψ_v`.

`KPThetaWhittakerPlaceRelationsStatement` asserts the property on the number field cover of
`KPThetaWhittakerStatement`, with the data and quantifiers of
`KPThetaWhittakerPlaceCorrectionStatement`.

## Relation to the source

Kazhdan and Patterson write the relations `(*)` (p. 119) through the coefficients `T(s, ·, η, η')`
of the intertwining operators of the simple reflections (§I.3). Given the transformation law of the
coefficient function, Theorem I.2.9(d) and §I.3, p. 76, make them equivalent to the vanishing of
the functional `λ(c)` on the kernel of `I_{w₀}`; the Lean statement takes this form, the one in
which the coefficients enter the descent of §I.4, p. 85, and Theorem I.4.2, p. 87, for
`c(u) = c_{S ∪ {v}}(η ι_v(u))`. The relations are expected because, as Kazhdan and Patterson
observe on p. 118, the Whittaker functional of the residue factors through the long intertwining
operator: by Theorem II.2.1 (stated globally in `KPExceptionalGlobalKernelStatement`), `θ(f)`
vanishes when the normalized long intertwining operator vanishes on `f`. If `I_v(φ) = 0`, then for
every section `f` that is `φ` at `v` and
spherical outside `S ∪ {v}`, the Whittaker coefficient of `θ(f)` vanishes, and its expansion in
the coefficient functions at `S ∪ {v}` gives, at `η ∈ H̃_𝔸(S)`, the sum
`∑_u c_{S ∪ {v}}(η ι_v(u)) J_v(φ)(u)` times the partial Whittaker integral at `S`; the separation
of Lemma I.3.1 (stated globally in `KPPlaceSetWhittakerSeparationStatement`) then gives the
vanishing of the sum. For `S ⊇ S₀` the place `v` is a finite place where the hypotheses of
§I.4 hold.
