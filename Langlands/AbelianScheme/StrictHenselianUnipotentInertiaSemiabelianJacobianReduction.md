# The Galois criterion over a strictly Henselian trait from Jacobian quotients

`Langlands.AbelianScheme.StrictHenselianUnipotentInertiaSemiabelianJacobianReductionStatement`
is the implication that the four statements

- `JacobianQuotientStatement.{u}` (every abelian variety over an infinite
  field is the image of a surjective homomorphism from the Jacobian of a
  smooth proper geometrically connected curve),
- `SurjectiveHomQuasiSectionStatement.{u}` (a surjective homomorphism
  `f : A ⟶ B` of abelian varieties over a field has a homomorphism
  `g : B ⟶ A` with `f ∘ g` multiplication by a positive integer),
- `JacobianPotentialSemiabelianStatement.{u}` (the Jacobian of a curve over
  the fraction field of a discrete valuation ring acquires semiabelian
  reduction over a finite separable extension), and
- `StrictHenselianUnipotentInertiaIsogenyFactorStatement.{u}` (semiabelian
  reduction descends to an isogeny factor on which inertia acts
  unipotently)

together imply `StrictHenselianUnipotentInertiaSemiabelianStatement.{u}`:
over a strictly Henselian discrete valuation ring, an abelian variety on
whose rational `ℓ`-adic Tate module the inertia group acts unipotently has
semiabelian reduction (SGA 7 I, Exposé IX, Corollaire 3.8, (vi) ⇒ (i)).
All five statements are taken at the same universe `u`. The module proves
the implication, as the theorem
`strictHenselianUnipotentInertiaSemiabelianJacobianReduction`.

## Proof of the reduction

Assume the four premises and let `W`, `L`, `A`, `N` and `ℓ` be as in the
target: `W` is a strictly Henselian discrete valuation ring with fraction
field `L`, `A` is an abelian variety over `L` with Néron model `N` over
`W`, the prime `ℓ` is a unit in `W`, and every element of the finite étale
fundamental group of `Spec L` acts unipotently on the rational `ℓ`-adic
Tate module of `A` at every geometric point.

1. The field `L` is infinite. Otherwise `W`, which embeds in `L`
   (`IsFractionRing.injective`), would be a finite domain, hence a field
   (`Finite.isField_of_domain`), and a discrete valuation ring is not a
   field (`IsDiscreteValuationRing.not_isField`).
2. `JacobianQuotientStatement`, applied to `L` and `A`, gives a smooth
   proper curve `c : C ⟶ Spec L`, an abelian variety `J` over `L` with a
   morphism `F` having the Albanese property of `C`, and a homomorphism
   `f : J ⟶ A` whose underlying morphism of schemes is surjective.
3. `SurjectiveHomQuasiSectionStatement`, applied to `f`, gives
   `i : A ⟶ J` and `n > 0` with `i ≫ f = n • 𝟙 A`.
4. `JacobianPotentialSemiabelianStatement`, applied to `W`, `L`, `C`, `J`
   and `F`, gives a finite separable extension `L'` of `L` such that, for
   every discrete valuation ring `W'` with fraction field `L'` and a local
   homomorphism `W → W'` compatible with `W → L → L'`, the base change of
   `J` to `L'` has a Néron model over `W'` with geometric semiabelian
   reduction.
5. Such a ring `W'` exists. Make `L'` a `W`-algebra through
   `W → L → L'`. The ring `W` is a Noetherian local domain of Krull
   dimension one (`IsDiscreteValuationRing.ringKrullDim_eq_one`), so
   `NoetherianValuativeCriterion.exists_valuationSubring_dominates` gives
   a valuation subring `V` of `L'` that is a discrete valuation ring,
   contains the image of `W`, and whose nonunits meet `W` in the maximal
   ideal of `W`. Restricting the codomain of `W → L'` makes `V` a
   `W`-algebra. Its structure map is a local homomorphism: if `a` in `W`
   is not a unit, it lies in the maximal ideal, so its image is a nonunit
   of `V`. The fraction field of `V` is `L'`, and both scalar towers hold
   by definition of the algebra structures.
6. Step 4 at `W' = V` gives a Néron model `N'` of the base change of `J`
   with geometric semiabelian reduction, and
   `StrictHenselianUnipotentInertiaIsogenyFactorStatement`, applied to
   `W`, `L`, `A`, `N`, `ℓ`, the unipotence hypothesis, `J`, `f`, `i`, `n`,
   `L'`, `V` and `N'`, gives `N.HasGeometricSemiabelianReduction`.

The proof does not use that `W` is Henselian or that its residue field is
separably closed, except through the fourth premise.

## Relation to the sources

Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX
(Lecture Notes in Mathematics 288, 1972), in the registered transcription,
proves the implication (vi) ⇒ (i) of Corollaire 3.8 from Corollaire 3.7
(an open subgroup of inertia acts with echelon two, by the cohomological
monodromy theorem) and the criterion 3.5 (echelon two implies semistable
reduction, by the orthogonality theorem). The module
`Langlands/AbelianScheme/StrictHenselianUnipotentInertiaSemiabelianReduction.lean`
proves the reduction of the same target to those two statements.

The reduction of the present module is modelled instead on the way
Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §7.4, deduce the
potential semiabelian reduction of abelian varieties (Theorem 1, printed
p. 181). In the discussion following Theorem 1 (printed pp. 181–182), the
Jacobian of a smooth proper curve acquires semiabelian reduction after a
finite separable extension, by the potential semistable reduction of
curves. A general abelian variety `A_K` sits in an exact sequence
`0 → A'_K → J_K → A_K → 0` of abelian varieties whose middle term `J_K` is
a product of Jacobians (the book refers to Serre for this). Lemma 2
(printed p. 182) then passes semiabelian reduction to the quotient: by
Poincaré's complete reducibility theorem, `J_K` is isogenous to
`A'_K × A_K`, and semiabelian reduction is invariant under isogeny (§7.3,
Corollary 7, printed p. 180). That argument works
over the extension field throughout.

The premises of the present module correspond to these steps as follows.

- The third premise, `JacobianPotentialSemiabelianStatement`, is the
  Jacobian case of the discussion following Theorem 1.
- The first premise, `JacobianQuotientStatement`, replaces the product of
  Jacobians by a single one: it is Theorem 10.1 of J. S. Milne,
  *Jacobian varieties* (1986; author's revision of June 12, 2021,
  PDF p. 33): an abelian variety over an infinite field is the image of a
  surjective homomorphism from one Jacobian. This is why the proof first
  shows that `L` is infinite.
- The second premise, `SurjectiveHomQuasiSectionStatement`, is the form in
  which complete reducibility is used: a homomorphism `i : A ⟶ J` with
  `i ≫ f = n • 𝟙 A`, rather than a complement up to isogeny.
- The fourth premise, `StrictHenselianUnipotentInertiaIsogenyFactorStatement`,
  replaces Lemma 2. It passes semiabelian reduction from `J` over `L'` to
  `A`, and also descends it from `L'` to `L` under unipotent inertia; its
  page
  `Langlands/AbelianScheme/StrictHenselianUnipotentInertiaIsogenyFactorStatement.md`
  gives the argument.

Neither echelon two nor the orthogonality theorem enters.
