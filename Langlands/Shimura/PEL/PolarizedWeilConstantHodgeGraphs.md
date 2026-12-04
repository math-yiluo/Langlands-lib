# The constant polarized Hodge graph comparison

This module classifies the invariant, self-annihilating lifts of the Hodge
step on the constant first-order lift of a polarized abelian scheme with
algebra action over a field of characteristic zero. They correspond to the
graph parameters whose reduced cross forms are symmetric and Rosati balanced.

## Successive reduction of the constant reference

Let `s : S ⟶ T` and `q : Q ⟶ S` be morphisms of quasi-separated schemes with
surjective composite `r`. Let `Y` be a polarized action over `T`. Transport the
pullback of `Y` along `r` to the successive base change of its abelian scheme
along `s` and then `q`, using the canonical composition comparison. Two private
lemmas show that the transported data are the successive pullbacks:

- the transported action of each `a` is the successive rational base change of
  the action of `a`. This follows from the intertwining property of the
  transport and naturality of the comparison on rational homomorphisms;
- the transported polarization is the successive pullback of the polarization.
  This follows from composition coherence of pullback of dual-valued maps and
  cancellation of transport along inverse comparisons.

## The residue presentation

Let `κ` be a field and `R = κ ⊕ κⁿ` (`TrivSqZeroExt κ (Fin n → κ)`), with
square-zero ideal `J`. The residue presentation `coefficientResidueSchemeIso κ n` identifies `Spec (R ⧸ J)` with `Spec κ`. Its two identities express the marking in terms of `quotientBaseMap J`.

- By `coefficientResidueSchemeIso_comp`, the residue presentation followed by the spectrum of the first projection `R → κ` is `quotientBaseMap J`.
- By `coefficientQuotient_comp_constant`, this quotient map followed by the spectrum of the constant section `κ → R` is the residue presentation.

## Polarized Hodge steps on the constant lift

Let `κ` have characteristic zero (`Algebra ℚ κ`) and let `Y` be a polarized
action of the `ℚ`-algebra with involution `D` on an abelian scheme `A` over
`Spec κ`. Fix the following data:

- a finite affine open cover `U` of `A`, with an involutive index map `β`
  compatible with inversion;
- a complement `Q` of the finite-dimensional first Hodge step `F` in
  `H¹_dR(A/κ)`;
- `n` and the constant lift `Aₛ`, the base change of `A` along the constant
  section `Spec R → Spec κ`, with the scalar extension `Uₛ` of `U`.

The reference over `R ⧸ J` is the pullback of `Y` along the residue
presentation, transported to the reduction of `Aₛ` by `constantReductionIso`.
Write `Y₀` for this reference, with the successive pullback `W` of the dual
witness of `Y`. Let `tens` be an Artinian Poincaré tensor family. It is
perfect at `J` and compatible with Hodge steps, the polarization swap and
markings. Assume naturality of dual abelian base change. Let `⟨-, -⟩` be
`tens.polarizationPairing` of the polarization of `Y₀` on `H¹_dR(Aₛ/R)`,
computed on `Uₛ`. It is a perfect pairing, given as an isomorphism with the
dual module. The proof proceeds as follows:

1. **Self-annihilation of the Hodge step.** Apply
   `markedHodgeF1_selfOrthogonal_of_rationalSimilitude` to the identity
   marking with multiplier `1`. Its multiplier hypothesis reduces to the
   successive pullback description of the polarization above. The marked
   Hodge step along the identity is the Hodge step of `H¹_dR(Aₛ/R)`, so this
   step equals its own annihilator.
2. **Constant coordinates.** Let `E : (R ⊗ F) × (R ⊗ Q) ≃ H¹_dR(Aₛ/R)` be
   `constantHodgeCoordinates`. It carries the first summand onto the Hodge
   step, so `y.2 = 0` exactly when `⟨E(z, 0), E y⟩ = 0` for all `z`.
3. **Skewness.** The pairing is skew by `polarizationPairing_skew`.
4. **Reduced cross pairing.** `constantPolarizedCross` is the resulting
   isomorphism `Q ≃ Module.Dual κ F`, namely `transportedReducedCross` of
   `E` and the pairing.
5. **Actions.** In the coordinates `E`, the action `T_a` of `a ∈ D` on the
   reference is `constantHodgeAction` of the field action. It preserves the
   first summand, and its first-summand action is the rational Hodge pullback
   `ρ_a` of the field action. By the Rosati compatibility of `Y₀` and the
   dual endomorphism compatibility of `tens`, `polarizationPairing_adjoint`
   gives `⟨T_a x, y⟩ = ⟨x, T_{a*} y⟩`.
6. **Graph criterion.** `mem_polarizedGraphSubmodule_iff` then shows: a
   parameter `f : F →ₗ[κ] κⁿ ⊗ Q` lies in `polarizedGraphSubmodule` for the
   reduced cross pairing and `ρ` exactly when the image under `E` of the
   graph of `f` equals its own annihilator and is stable under every `T_a`.
7. **Classification.** `constantHodgeGraphEquiv` identifies complemented lifts
   of the Hodge step with graph parameters. Every lift is the image under `E`
   of the graph of its parameter. The proof compares memberships through
   `constantHodgeGraphEquiv` and `Submodule.mem_map_equiv`, after retyping
   the underlying submodule of the lift with the semiring structure inferred
   directly on `R`. Restricting the identification gives
   `constantPolarizedHodgeGraphEquiv`: the `PolarizedHodgeSteps` of the
   reference for this pairing are equivalent to `polarizedGraphSubmodule` for
   `constantPolarizedCross` and `ρ`.

## Source

Lan, *Arithmetic compactifications of PEL-type Shimura varieties*,
14 March 2021 revision, Corollary 2.2.4.8(1)–(2), printed p. 157
(PDF p. 185), gives the filtered polarization and endomorphism criteria.
The reduced cross pairing expresses these conditions in the split graph
coordinates of the constant lift.
