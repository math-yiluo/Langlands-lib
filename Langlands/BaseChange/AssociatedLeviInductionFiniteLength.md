# Twisted traces of associated relative inductions of finite-length coefficients

`twistedLeviAssociatedInduction_of_localIntegrability` proves
`TwistedLeviAssociatedInductionStatement.{u,v,z}` from local integrability of
twisted characters, `TwistedCharacterLocalIntegrabilityStatement.{u,v,max v z}`,
in the universe `max v z` of the induced carriers. In the statement the
coefficient `(ρ, a)` is a finite-length admissible σ-pair on the flattened Levi
`M = B.flatten Q`, `N = B.flatten S` is conjugate to `M` by a permutation in
`blockWeyl B`, and the two normalized relative inductions carry arbitrary
coefficient operators acting by the same linear map as `a`. The irreducible
case is `twistedDistribution_associatedInduction_of_irreducible` in the module
`Langlands.BaseChange.AssociatedLeviInducedTrace`. This module extends it to
finite length.

## Declarations

- `compTwistingEquiv`: a twisting isomorphism of `ρ` for an automorphism `θG`
  pulls back to a twisting isomorphism of `ρ ∘ f` for `θH`, along a
  homomorphism `f` with `f ∘ θH = θG ∘ f`. The underlying linear equivalence is
  unchanged.
- `leviConjugation_symm_leviAut`: the inverse Levi conjugation by a permutation
  matrix commutes with the entrywise action `leviAut σ`, since permutation
  matrices have entries `0` and `1` (`entrywiseAut_permutation`).
- The private `relativeLeviHalfModulus_leviAut` shows that the relative half
  modulus `relativeLeviHalfModulus T B S` is invariant under `leviAut σ`. The
  modulus of `B.flatten S` is the product of the modulus of `B` and the refined
  modulus (`NestedInductionProof.leviModulus_flatten`), and both Levi moduli
  are σ-invariant (`leviModulus_leviAut`). So the refined modulus, and its
  positive square root, are σ-invariant.
- `twistedLeviAssociatedInduction_of_localIntegrability`: the statement.

## Proof

Let `e' : M_N ≃ M_M` be the inverse of the continuous Levi conjugation, `νN` a
Haar measure on `M_N` and `νM` its image under `e'`, again a Haar measure.

**Fixed linear maps on tests.** `twistedLeviInductionTransfer` gives, for each
of `M` and `N`, a linear map `CT` from Schwartz–Bruhat tests on `M_B` to tests
on the Levi. Each `CT` does not depend on the coefficient: for every admissible
coefficient with a twisting isomorphism, the twisted distribution of the
relative induction equals the coefficient's twisted distribution composed with
`CT`. Twisting by the relative half modulus `χ` with the same linear operator
composes the coefficient distribution with multiplication by `χ`
(`twistedDistribution_twist_eq_comp`, `characterMultiplyTest`). On `N`, the
twisted distribution of `ρ' ∘ e'` for `νN` is that of `ρ'` for `νM` composed with
the pullback of tests along `e'⁻¹` (`twistedDistribution_comp_equiv`). Hence
for every admissible `ρ'` of `M_M` with a twisting isomorphism `a'`, the two
induced twisted distributions are `Θ ∘ X` and `Θ ∘ Y`, where
`Θ = twistedDistribution νM ρ' a'`. Here
`X = characterMultiplyTest χQ ∘ CT_M` and
`Y = pullback(e'⁻¹) ∘ characterMultiplyTest χS ∘ CT_N` are independent of
`(ρ', a')`.

**Reduction to irreducible constituents.** The distributions `Θ` on `M_M` with
`Θ ∘ X = Θ ∘ Y` form a submodule `L`. By the constituent span theorem
`twistedDistribution_mem_of_finiteLength` (module
`Langlands.BaseChange.TwistedCharacter.Devissage`), the twisted distribution
of the finite-length pair `(ρ, a)` lies in `L` once the twisted distribution
of every irreducible admissible subquotient `D'`, with every twisting
isomorphism `A'`, lies in `L`. For such `(D', A')` the relative half moduli
are σ-invariant, so `twistTwistedIntertwiner` gives operators on the twisted
coefficients with the same linear map as `A'`. On `N` it is applied to the
pullback `compTwistingEquiv` of `A'` along the inverse conjugation, using
`leviConjugation_symm_leviAut`. The irreducible theorem
`twistedDistribution_associatedInduction_of_irreducible` gives equality of
the two induced twisted distributions. These are `Θ' ∘ X` and `Θ' ∘ Y` for
the distribution `Θ'` of `(D', A')`, so `Θ'` lies in `L`.

Finally, the two induced twisted distributions in the statement are
`Θ ∘ X` and `Θ ∘ Y` for `Θ = twistedDistribution νM ρ a`, and `Θ ∈ L`.

## Sources

- J. D. Rogawski, *Trace Paley-Wiener theorem in the twisted case*,
  Transactions of the American Mathematical Society 309 (1988), 215–229,
  §3 (printed p. 218) and the proof of Lemma 8.2 (printed pp. 222–223). There
  the associated-induction identity `i_{G N(w)} ∘ w (σ) = i_{G M(w)} (σ)` is
  stated for all `σ ∈ R(M(w)*)` as an identity in `R(G*)`, with the induction
  maps of §3. Here `R(G*)` is the quotient of `R₀(G*) ⊗_ℤ ℂ` by the
  root-of-unity scaling relations `[π^c] − c[π]` (§2, printed pp. 216–217). The
  formulas (a) and (b) of Lemma 8.2 are congruences modulo `R(G*)°`. Here the
  identity is proved as an equality of twisted distributions. The passage from
  irreducible to finite-length coefficients uses that both induced twisted
  traces factor through the coefficient's twisted trace by fixed test-transfer
  maps, together with twisted dévissage
  (`twistedDistribution_mem_of_finiteLength`).
- J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley-Wiener theorem for
  reductive p-adic groups*, Journal d’Analyse Mathématique 47 (1986), 180–192,
  Lemma 5.4(iii).
