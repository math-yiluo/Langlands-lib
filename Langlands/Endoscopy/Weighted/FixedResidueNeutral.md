# Fixed integral points with trivial reduction lie in the neutral fixed group

Lean module: `Langlands.Endoscopy.Weighted.FixedResidueNeutral`.

Throughout, `R` is a Noetherian domain with fraction field `K`, `M` a smooth
`IntegralModel R K G` of a group `G` over `K`, `α` an automorphism of `G` with
`α^m = 1` for a positive `m` that is a unit of `R`, and `f : M.Hom M α.asIso.hom`
an extension of `α` to `M` with `IsIso f.hom`. `i : D ⟶ G` is a neutral
representative of the fixed group of `α` (`IsConnectedFixed α i`).

## `exists_neutralFixedComponent`

There are group schemes `C` and `N` over `R`, a closed subgroup `c : C ⟶ M.group`
representing the fixed points of `f.hom` on all test schemes, a relative
identity component `n : N ⟶ C` of `C` (`IsRelativeIdentityComponent C n`), and
an isomorphism `ψ` from `D` to the generic fibre of `N` such that

$$\psi \circ (n \circ c)_K \circ \texttt{M.genericIso} = i .$$

The cyclic group `ULift (Multiplicative (ZMod m))` acts on `M.group` through
the powers of `f.hom`, of order dividing `m` because model homomorphisms are
determined by their generic fibres (`IntegralModel.hom_eq_of_generic`). The
fixed subgroup `C` is closed and smooth (`cyclicFixedSubgroupSmooth`) and has a
smooth relative identity component `N` with geometrically connected fibres
(`RelativeIdentityComponent.smoothExistence`). The generic fibre of `C`
represents the fixed points of `α`. Over the field `K` the generic fibre of
`n` is an open, hence closed, immersion
(`isClosedImmersion_of_isOpenImmersion_of_field`) from a connected group, and
`D` is a connected open subgroup of the same fixed group, so
`exists_iso_of_isOpenImmersion_of_connected` identifies both with its identity
component. The construction follows the proof of
`exists_reductive_neutralFixedModel` (module `IntegralFixedReductionProof`),
without the reductivity of the fibres of `N`.

## `exists_neutral_of_residue_eq_one`

Let `B` be a local `R`-algebra and `y` a point of `M.group` with values in `B`
that is fixed by `f.hom` and whose image in the residue field of `B` is the
identity. Then for every `K`-algebra `L` with compatible `R`-algebra structure
and every `R`-algebra map `g : B → L` there is a point `d` of `D` with values in
`L` whose image in `G` corresponds to the image of `y` in `M.group(L)` under
`M.genericModelPointEquiv L`.

The point `y` factors through `C`. Its residue point is the identity, which
lies in the open subgroup `N`. In the spectrum of the local ring `B` every point
specializes to the closed point (`range_subset_of_residue`), so the open
preimage of `N` is everything and `y` factors through `N`
(`FiniteEtaleImage.liftOver`). The generic point of `y` with values in `L` is
therefore a point of the generic fibre of `N`, which `ψ⁻¹` carries into `D`.

## Provenance

This is the step "the old and new integral factors differ by an `α`-fixed
element specializing to the identity, hence lying in the open relative
identity component of the smooth fixed group, whose generic points lie in `D`"
of the geometric fixed-coset argument for step (1) of the proof of Lemma 5.7(i)
in J.-L. Waldspurger, *L'endoscopie tordue n'est pas si tordue, intégrales
orbitales* (manuscript, pp. 65–66). The relative identity component of a smooth
group scheme is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Definition 4.1.18, printed p. 162, after SGA 3, Exp. VI_B, Theorem 3.10.
