# Every endoscopic datum with trivial cocycle comes from a refined one (Kaletha 2016, §5.3)

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §5.3, printed p. 598: every endoscopic datum
`(H, 𝓗, s, η)` with `s ∈ Z(Ĥ)^Γ` comes from a refined endoscopic datum `(H, 𝓗, ṡ, η)`, where
`ṡ ∈ Z(Ĥ̄)⁺` maps to `s`.

The theorem `Langlands.Endoscopy.Rigid.refinementExists` proves the statement
`Langlands.Endoscopy.Rigid.RefinementExistsStatement` of
`Langlands.Endoscopy.Rigid.RefinedDatumStatement`. Given the dual-group data of `G`
(`IsDualGroupData L.group dG q jG xG`), the endoscopic group of `D`
(`IsEndoscopicGroup D dH q jH xH`), compatible dual tori (`IsCompatibleDualTori dG dH jG jH ℓ`),
the canonical embedding of the centre, a Weil group `WF` with dense image under `q`, a central
isogeny `XH.q : H → H̄`, and `D.cocycle w = 1` for every `w`, the theorem produces
`s : ReductiveDualPlus hXH` with `IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s`.

The hypothesis `L.IsReductiveModel` is not used (binder `_hred`).

## Auxiliary declarations

In the namespace `Langlands.Endoscopy.Rigid`, for a group scheme `H` over a field `F`, affine
over `Spec F`, a separable closure `K` of `F`, pinning data `d : GaloisPinningData F K H` and
`hH : IsConnectedReductive H`:

- `pinnedProjection d hH : X_*(T̄_K) →ₗ[ℤ] π₁(H)`: the projection `X_*(T̄_K) → π₁(H)` of the
  presentation `pinnedChoice d hH` (whose maximal torus is the torus `T̄` of `d`), followed by the
  canonical comparison map `(pinnedChoice d hH).comparison K (chosenChoice F H hH)` to the chosen
  presentation of `fundamentalGroup F H K hH`.
- `isPinnedProjection_pinnedProjection`: `pinnedProjection d hH` is a pinned projection
  (`IsPinnedProjection d hH`). The witness `g ∈ H(K)` and torus isomorphism are those supplied
  by `algebraicFundamentalGroupComparison` for the pair `pinnedChoice d hH`, `chosenChoice F H hH`.
- `pinnedProjection_surjective`: it is surjective, since the comparison map is bijective and the
  quotient map `Submodule.mkQ` is surjective.
- `ker_pinnedProjection`: its kernel is the integral coroot span `d.rootDatum.corootSpan ℤ`. The
  comparison map is injective, so the kernel is that of the quotient map, namely the coroot
  image of the presentation `pinnedChoice d hH`. `Choice.corootImage_eq_corootSpan` (module
  `Langlands.Endoscopy.LocalDuality.MaximalTorusQuotientProof`) identifies that image with the
  coroot span of the root datum of `d`.

## The proof

1. **`s ∈ jG(T̂_G)`.** The datum gives `(D.s, 1) ∈ L.group`: `D.s_mem` states
   `D.s * L.twist⁻¹ ∈ L.dual`, and the twist of a standard datum is `1`. For every `t ∈ T̂_G`,
   compatibility of the dual tori (`IsCompatibleDualTori.torus`) writes `jG t` as `jH (t ∘ ℓ)`.
   That element lies in `D.dual`, since `(jH (t ∘ ℓ), 1) ∈ D.group` (the field `torus_mem` of
   `IsEndoscopicGroup D dH q jH xH = IsDualGroupData D.group dH q jH xH`), so it
   commutes with `D.s` (`EndoscopicDatum.commute_s_of_mem_dual`). The centraliser
   condition (the field `centralizer_le` of `IsDualGroupData L.group dG q jG xG`) then gives `t₀` with `jG t₀ = D.s`. Put
   `t := t₀ ∘ ℓ ∈ T̂_H`, so that `jH t = D.s`.

   Kaletha takes `s ∈ Z(Ĥ)` as part of the definition of an ordinary endoscopic datum
   (§5.3, p. 598). In the matrix model,
   `D.s` is an ambient matrix whose membership in the image of `jH` has to be proved. The
   compatibility `jG(T̂_G) = jH(T̂_G ∘ ℓ) ⊆ Ĥ` together with the centraliser condition for `Ĝ`
   puts `D.s` in the image of `jG` directly, without using semisimplicity; in particular the
   semisimplicity argument suggested in the statement's Markdown is not needed.

2. **`t` is trivial on the coroot span of `H`.** For a nonzero coroot `y` of `dH`, the root
   condition (the field `roots_eq` of `IsDualGroupData` for `H`) gives a nontrivial root homomorphism `u` with
   `IsDualRootHom D.group jH y u`. Then `apply_eq_one_of_isDualRootHom` with `jH t = D.s` gives
   `t (ofAdd y) = 1`. The same holds trivially for `y = 0`. `Submodule.span_induction` extends
   this to `dH.rootDatum.corootSpan ℤ`.

3. **Descent to `π₁(H)`.** Let `p := pinnedProjection dH hXH.reductive`. Its kernel is the coroot
   span (`ker_pinnedProjection`), and `t` kills it. Since `p` is surjective,
   `MonoidHom.liftOfRightInverse` gives a character `χ : ReductiveCenterDual hXH` with
   `χ ∘ p = t`, that is `pinnedCenter p χ = t`.

4. **`t` is fixed by the Weil group.** For `w ∈ WF`, `IsDualGroupData.galois` for `H` gives `g`
   with `(g, w) ∈ D.group` such that conjugation by `g` acts on `jH(T̂_H)` as `w` does. The
   conjugation property `D.conj` of the datum at `(g, w)`, together with `D.cocycle w = 1`, gives
   `g D.s g⁻¹ = D.s`. Hence `jH (w · t) = g (jH t) g⁻¹ = jH t`, and injectivity of `jH` gives
   `w · t = t` (as an equation of the action `dualAct q` of `WF` on `T̂_H`).

5. **`t` is fixed by `Γ`.** The torus `T̄` of `dH` splits over `K`. So
   `torusLatticeGaloisContinuity` (module `Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof`)
   gives an intermediate field `E` whose fixing subgroup acts trivially on the cocharacter
   lattice. For `σ ∈ Gal(K/F)`, the left coset `σ · Fix(E)` is open
   (`IntermediateField.fixingSubgroup_isOpen`). Density of `q(WF)` gives `w` with `q w = σ g` and
   `g ∈ Fix(E)`. Then `ρ((q w⁻¹)⁻¹) = ρ(σ) ρ(g) = ρ(σ)` on cocharacters, and step 4 applied to
   `w⁻¹` gives `t(σ · ν) = t(ν)` for every cocharacter `ν`.

6. **`χ` is Galois fixed.** Every `m ∈ π₁(H)` is `p ν` for some `ν` (`pinnedProjection_surjective`).
   `IsPinnedProjection.galois` (module `Langlands.Endoscopy.Rigid.RefinedCocycleProof`) writes
   `σ · p ν` as `p (σ · ν)`. So `χ (σ · m) = t (σ · ν) = t ν = χ m`, which is
   `IsGaloisFixedCenter χ`.

7. **Lifting to `Z(Ĥ̄)⁺`.** `XH.q` is a central isogeny, so `centerImageSurjective` (module
   `Langlands.Endoscopy.Rigid.CenterImageSurjectiveProof`) gives `s : ReductiveDualPlus hXH`
   with `centerImage s = χ`. The fields `dualGroup`, `endoscopic`, `dualTori` and `center` of
   `IsRefinedEndoscopicDatum` are the hypotheses. The field `image` holds with the pinned
   projection `p`: `jH (pinnedCenter p (centerImage s)) = jH (pinnedCenter p χ) = jH t = D.s`.
