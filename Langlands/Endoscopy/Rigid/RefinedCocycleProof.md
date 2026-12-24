# A refined endoscopic datum has trivial cocycle (Kaletha 2016, §5.3)

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §5.3, printed p. 598: for a refined endoscopic
datum `(H, 𝓗, ṡ, η)` the image `s` of `ṡ` in `Z(Ĥ)` is `Γ`-fixed, so the underlying endoscopic
datum `(H, 𝓗, s, η)` has `s ∈ Z(Ĥ)^Γ`.

The theorem `Langlands.Endoscopy.Rigid.refinedCocycle` proves the statement
`Langlands.Endoscopy.Rigid.RefinedCocycleStatement` of
`Langlands.Endoscopy.Rigid.RefinedDatumStatement`: if
`IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s` holds, then the cocycle
`D.cocycle` of the standard endoscopic datum `D` is `1` at every `w`.

Of the fields of `IsRefinedEndoscopicDatum`, the proof uses only `endoscopic` (the Galois
condition of `IsDualGroupData D.group dH q jH xH`) and `image` (a pinned projection `p` with
`jH (pinnedCenter p (centerImage s)) = D.s`). The fields `dualGroup`, `dualTori` and `center`
and the data `XG`, `dG`, `jG`, `xG`, `ℓ`, `ζ` are not used; the field `F` is arbitrary. The proof
uses neither `CenterImageSurjectiveStatement` nor the second part of `CenterImageStatement`.

## Auxiliary declarations

In the namespace `Langlands.Endoscopy.Rigid`, for a group scheme `H` over a field `F`, affine
over `Spec F`, and a field extension `K / F`:

- `galoisPinning_isMaximalTorus d`: the torus `T̄` of pinning data
  `d : GaloisPinningData F K H` is a maximal torus of `H` over `F` (`IsMaximalTorus d.inclusion`).
  The torus is split over `K`, hence affine (`SplittingAssembly.isAffine_of_isTorus`);
  `Spec K → Spec F` is flat and surjective (`fieldExtension_fpqc`), so the closed subgroup
  `T̄_K ⊆ H_K` descends to a closed subgroup over `F`
  (`IsClosedSubgroup.of_baseChange_of_isAffine`), and maximality descends as well
  (`IsMaximalTorus.of_baseChange`). The module
  `Langlands.GroupScheme.SimplyConnected.DescendedComponentPinning` contains the same argument
  as a private lemma.
- `pinnedChoice d hH : Choice F H`: the presentation of `π₁(H)` whose maximal torus is `T̄`, with
  inclusion `d.inclusion`; the remaining data (the derived subgroup and its simply connected
  cover) are those of `chosenChoice F H hH`.
- `IsPinnedProjection.eq_comparison`: a pinned projection `p` (`IsPinnedProjection d hH p`) is
  the canonical comparison map from the presentation `pinnedChoice d hH` to `chosenChoice F H hH`,
  applied after the projection `X_*(T̄_K) → π₁(H)` of `pinnedChoice d hH`. The witness `g ∈ H(K)`
  and isomorphism `e : T̄_K ≅ T_K` of `IsPinnedProjection` satisfy the hypothesis of the
  conjugation law in `algebraicFundamentalGroupComparison` (the proof of
  `AlgebraicFundamentalGroupComparisonStatement`), which identifies the comparison of
  `(pinnedChoice d hH).projection K ν` with `(chosenChoice F H hH).projection K (ν ≫ e.hom) = p ν`.
- `IsPinnedProjection.galois`: a pinned projection is Galois equivariant,
  `p (σ ν) = σ (p ν)` for the Galois actions on `X_*(T̄_K)`
  (`cocharacterLattice.galoisRepresentation`) and on `π₁(H)` (`fundamentalGroupGalois`). By
  `eq_comparison` both sides are values of the comparison map, which is Galois equivariant by
  `algebraicFundamentalGroupComparison`. The Galois action on the quotient
  `(pinnedChoice d hH).atChoice K` of `X_*(T̄_K)` is induced from that on `X_*(T̄_K)`, so the
  projection of `σ ν` is by definition `σ` applied to the projection of `ν`.
- `centerImage_isGaloisFixedCenter s`: for `ṡ ∈ Z(Ĝ̄)⁺` (`ReductiveDualPlus hX`), the image
  `centerImage s ∈ Z(Ĝ)` is `Γ`-fixed (`IsGaloisFixedCenter`); this is the first part of
  `CenterImageStatement` of `Langlands.Endoscopy.Rigid.RefinedCenterStatement`. For `m ∈ π₁(G)`,
  the map `π₁(G) → π₁(Ḡ)` is Galois equivariant (`algebraicFundamentalGroupMap`, the proof of
  `AlgebraicFundamentalGroupMapStatement`), so the images of `σ m` and of `m` in `π₁(Ḡ)` differ
  by `σ x − x` with `x` the image of `m`. That difference lies in `I π₁(G)`
  (`augmentationImageRed`), so the two classes in `π₁(Ḡ)/I π₁(G)` agree and `ṡ` takes the same
  value on them.
- `dualAct_pinnedCenter`: for a character `χ` of `π₁(H)` fixed by the Galois action, the element
  `pinnedCenter p χ = χ ∘ p` of the dual torus `T̂ = Hom(X_*(T̄_K), ℂˣ)` is fixed by
  `dualAct q (cocharacterLattice.galoisRepresentation F K d.torus) w` for every `w`. Evaluated at
  a cocharacter `y`, the left side is `χ (p ((q w)⁻¹ y)) = χ ((q w)⁻¹ (p y))` by
  `IsPinnedProjection.galois`, which equals `χ (p y)` because `χ` is Galois fixed.

## Proof

Let `w` be an element of the Weil group and let `p` be the pinned projection of the field
`image`, with `jH (pinnedCenter p (centerImage s)) = D.s`. Write `t = pinnedCenter p (centerImage s)`.

1. The field `galois` of `endoscopic` gives `g` with `(g, w) ∈ D.group` and
   `g · jH(t') · g⁻¹ = jH(dualAct … w t')` for every `t'` in the dual torus.
2. By `centerImage_isGaloisFixedCenter` and `dualAct_pinnedCenter`, `dualAct … w t = t`, so
   `g · D.s · g⁻¹ = g · jH(t) · g⁻¹ = jH(t) = D.s`; hence `D.s · g · D.s⁻¹ = g`.
3. The field `conj` of `D` applied to `(g, w) ∈ D.group` gives, in the first component,
   `D.s · g · D.s⁻¹ = D.cocycle w · g`. With step 2, `g = D.cocycle w · g`, so
   `D.cocycle w = 1`.

The module sets `backward.isDefEq.respectTransparency false`, as other modules of the Library
do.
