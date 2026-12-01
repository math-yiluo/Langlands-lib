# The square-integrable conjugate pair of a conjugate self-dual cuspidal class: proof

`Langlands.Global.Harris.conjugateSelfDualSquareIntegrablePair` proves the Library
statement `Langlands.Global.Harris.ConjugateSelfDualSquareIntegrablePairStatement`
([HarrisConjugateSquareIntegrablePairStatement](HarrisConjugateSquareIntegrablePairStatement.md#the-square-integrable-conjugate-pair))
at its universe parameters `u` (the CM field `E`) and `uV` (the factors of the
presentation witnessing the supercuspidal component at `v`). The statement is not
changed and the theorem has no extra premise.

Let `E` be a CM field with compact adele quotient, `c` a conjugate self-dual cuspidal
class of `GL_{r+1}` over `E` and `v` a finite place at which `c` has a supercuspidal
component (`c.HasSupercuspidalComponent.{u, uV} v`). The theorem produces a
representative `S` of `c` and a presentation `Q : CuspidalSpectralPresentation.{u, u} S`
whose local components are irreducible and admissible at every finite place and are
supercuspidal and square-integrable modulo the centre at `v` and at
`v̄ = conjPlace E v`.

## Implemented proof

The proof follows the route of the statement's Markdown; every step is a Library
theorem.

1. **The conjugate place.** `conjugateSelfDualSupercuspidalConjPlace` (it proves
   `ConjugateSelfDualSupercuspidalConjPlaceStatement.{u, uV}`) gives a supercuspidal
   component of `c` at `v̄`, from the one at `v` and conjugate self-duality.

2. **One representative.** Unfolding `c.HasSupercuspidalComponent v` gives a
   representative `S` of `c` (so `c = S.isoClass`) and a presentation
   `P₀ : CuspidalSpectralPresentation.{u, uV} S` supercuspidal at `v`. By
   `CuspidalOperatorRealization.IsoClass.hasSupercuspidalComponent_iff`, the
   supercuspidal component at `v̄` of step 1 is carried by a presentation
   `P₁ : CuspidalSpectralPresentation.{u, uV} S` of the same `S`.

3. **The presentation.** `cuspidalAllLocalIrreduciblePresentationExistence`, applied
   to `S` and `P₀`, gives `Q : CuspidalSpectralPresentation.{u, u} S` whose local
   components are irreducible and admissible at every finite place. This is the first
   conjunct of the conclusion; the representative is `S` itself, so `S.isoClass = c`
   holds by definition.

4. **Supercuspidality of `Q` at `v` and `v̄`.** Let `w` be `v` or `v̄` and `P` the
   presentation `P₀` or `P₁` supercuspidal at `w`. A supercuspidal local component is
   irreducible (the first datum of `LocalRealization.IsSupercuspidal`), and so is
   `Q.localComponent w`. `CuspidalSpectralPresentation.localComponent_isoClass_eq`
   then gives `(P.localComponent w).isoClass = (Q.localComponent w).isoClass`, and
   `LocalRealization.IsSupercuspidal.of_isoClass_eq` transfers supercuspidality from
   `P.localComponent w` to `Q.localComponent w`.

5. **Square-integrability.** `conjugateSelfDualUnitaryCentralCharacter` gives `S` a
   unitary central character, so `S.realization` is unitarizable
   (`CuspidalOperatorRealization.isUnitarizable_of_hasUnitaryCentralCharacter`), and
   so is every local component of `Q`
   (`CuspidalSpectralPresentation.localComponent_isUnitarizable`, module
   `Langlands.Global.Arithmetic.HarrisFiniteCharacterCorrectionProof`). A unitarizable
   supercuspidal local component is square-integrable modulo the centre
   (`LocalRealization.isSquareIntegrable_of_isSupercuspidal`, same module); applied at
   `v` and `v̄` with step 4 this gives the last two conjuncts.

## Relation to the sources

The statement is derived: it specialises the hypotheses of Clozel's global transfer to
the division algebra (Clozel, *Représentations galoisiennes associées aux
représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991),
Théorème 3.3(i), printed p. 108) to a conjugate self-dual cuspidal source with a
supercuspidal component, as produced in Harris, *The local Langlands conjecture for
GL(n) over a p-adic field, n < p*, Invent. Math. 134 (1998), Proposition 4.8 (§4,
printed pp. 201–203). The two mathematical inputs of the proof are the passage of
supercuspidality from `v` to `v̄` under conjugate self-duality and the standard fact
that a unitary supercuspidal representation is square-integrable modulo the centre;
the Library proves both, and this module only assembles them on one presentation.
