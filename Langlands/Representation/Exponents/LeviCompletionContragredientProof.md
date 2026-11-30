# Contragredient reciprocity from the opposite Jacquet completion comparison

`Langlands.Aubert.General.RepresentedParabolic.leviCompletionContragredient`
proves `LeviCompletionContragredientStatement`: from the linear opposite
Jacquet completion comparison (`LeviCompletionOppositeJacquetStatement`) and
its Levi-equivariant, natural refinement (`LeviCompletionEquivarianceStatement`)
it constructs, for every actual rational parabolic `P = MN` and opposite
parabolic `P̄ = M N̄` as in `LeviJacquetContragredientStatement`, a natural
isomorphism `r_{P̄}(π̃) ≅ (r_P π)~` of normalized Jacquet modules on the
smooth category of `G(F)`, at the universes `u, v` of the target. The
comparison hypothesis is used only through the refinement.

The construction follows the contragredient calculation after Renard's
VI.9.7 theorem, printed p. 206 / PDF p. 212, and gives the natural
isomorphism (VI.9.6.2), printed p. 201 / PDF p. 207. The source is
`renard-2026-representations-groupes-reductifs-padiques`, David Renard,
*Représentations des groupes réductifs p-adiques*, French edition of
9 July 2026, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
Renard applies the comparison to `π̃`, identifies the `N`-fixed part of the
completion of `Ṽ` with `(V^*)^N ≃ (V_N)^*` and passes to smooth parts; the
Lean proof realizes each identification by an explicit linear equivalence
and checks Levi equivariance and naturality directly.

## Algebraic part

For a group `Γ`, a subgroup `N` and a representation `ρ`, the private lemma
`unipotentFunctionals_eq_fixedDual` shows that the Whittaker functionals
`Whittaker.functionals N 1 ρ` for the trivial character are exactly the
`N`-fixed vectors of the algebraic dual `ρ.dual`. Combined with
`Whittaker.functionalsLocalizationDualEquiv N 1 ρ`, this gives
`localizationDualFixedEquiv`: a functional `ℓ` on the coinvariants
`Jacquet.Localization.Coinvariants ρ N 1` corresponds to the fixed functional
`ℓ ∘ q`, where `q = Jacquet.Localization.mk ρ N 1` is the quotient map.

For a smooth `ρ` on a topological group with cofinal compact-open subgroups,
`CompactCompletion.dualCompletionEquiv` identifies the algebraic dual,
equivariantly, with the compact-open completion of the smooth contragredient.
Its restriction to `N`-fixed vectors (`fixedVectorsEquiv`), followed by
`completionFixed_eq_fixedVectors`, gives `localizationDualCompletionEquiv`
from the dual of the coinvariants onto `completionFixed` of the smooth
contragredient; it sends `ℓ` to `dualCompletionEquiv (ℓ ∘ q)`.

## The component equivalences

Let `N_G` be the image of `N(F)` in `G(F)`. Cofinality of compact-open
subgroups in `G(F)` and in `M(F)` comes from `compactOpenSubgroupBasis`.
For a smooth representation `π` of `G(F)`, the equivalence `D π` above sends
the algebraic dual of `r_P π` (whose underlying space is the coinvariant
space for `N_G`) onto the `N_G`-fixed completion of `π̃`. The refinement,
applied to the comparison hypothesis and evaluated at `π̃`, gives an
equivalence `φ π̃` from this space onto the completion of the unnormalized
Jacquet module of `π̃` along `P̄`. The inverse of
`leviJacquetCompletionNormalizationEquiv`, which does not change the
components, then lands in the completion of the normalized `r_{P̄}(π̃)`.
The composite is `L π`.

`L π` intertwines the dual action of `M(F)` on `(r_P π)^*` with the
completion action of `r_{P̄}(π̃)`. Write `c = δ_P^{-1/2}(z⁻¹)`, the value of
`leviInverseHalfCharacter` for `P` at the inverse of `z ∈ M(F)`. Evaluating
on a coinvariant generator shows that the dual action of `z`, pulled back
along `q`, is `c` times the translate of `ℓ ∘ q` by the image of `z` in
`G(F)`; here the two Levi embeddings into `G(F)` through `P` and through
`P̄` agree because `mbar ≫ pbar = m ≫ p`. Since `dualCompletionEquiv` is an
intertwiner, `D π` carries the dual action of `z` to `c` times the element
given by the translation clause of the refinement, and `φ π̃` carries that
element to the unnormalized Levi action of `z`. On each compact-open
subgroup of `M(F)`, `leviJacquetFunctor_obj_representation_twist` writes the
normalized action as the unnormalized one twisted by `δ_{P̄}^{-1/2}`. The
private lemma `oppositeLeviInverseHalfCharacter_inv` gives
`c = δ_{P̄}^{-1/2}(z)`: the character homomorphism law turns `c` into
`δ_P^{1/2}(z)`, the value of `leviInducingHalfCharacter`, and
`leviInducingHalfCharacter_eq_oppositeInverseHalf` (opposite Haar modulus
reciprocity) identifies it with the inverse half-character of `P̄`. This
makes `L π` an equivalence of representations `E π`.

## Naturality and smooth parts

For an intertwiner `f : π ⟶ σ`, pulling back the dual of `r_P f` along the
quotient map of `π` is the same as pulling back along `f` the functional
composed with the quotient map of `σ`. `dualCompletionEquiv_natural` then
shows that `D` sends the dual of `r_P f` to the fixed completion map of the
contragredient of `f`, and the naturality clause of the refinement carries
this to the completion map of `r_{P̄}` applied to that contragredient
morphism. So `E` commutes with these maps.

`smoothPartMapEquiv (E π)` restricts `E π` to smooth parts. The smooth part
of `(r_P π)^*` is the smooth contragredient `(r_P π)~`, and
`CompactCompletion.smoothCompletionEquiv` on `M(F)` identifies the smooth
part of the completion of `r_{P̄}(π̃)` with `r_{P̄}(π̃)` itself. Their
composite is an isomorphism `(r_P π)~ ≅ r_{P̄}(π̃)` in the smooth category
(`SmoothRep.mkIso`). Naturality in the opposite smooth category follows from
the naturality of `E` and `smoothCompletionEquiv_natural`, and
`NatIso.ofComponents` assembles the components. Its inverse has the
orientation of `LeviJacquetContragredientStatement`.
