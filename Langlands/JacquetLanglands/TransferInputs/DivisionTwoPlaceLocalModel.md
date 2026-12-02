# The two-place character identity from the trace identity at arithmetic local models

Module: `Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceLocalModel`.

## Statements

* `TwoPlaceLocalModelTraceIdentity : Prop`. For every number field `K`, central algebra `A` over
  `K` of dimension `n² > 1` which is a division algebra (every nonzero element is a unit), finite
  places `v ≠ w` at which `A` is a division algebra (`IsDivisionAt`), a third finite place `u`,
  splittings of `A` at every other finite place (`IsSplitAt`) and at the infinite places, every
  central division algebra `D` over the completion `K_v` with its module topology and an algebra
  isomorphism `K_v ⊗[K] A ≃ D`, and every irreducible admissible representation `B` of `Dˣ` on
  which the scalars act through a character of finite order, the conclusion of the two-place trace
  identity holds: `HasTwoPlaceTraceIdentity K_v D (n - 1) B`. The completion `K_v` carries its
  local field structure (`FiniteCompletion.valuativeRel`, `isNonarchimedeanLocalField`).

  The algebra `A` enters as a ring with every nonzero element a unit rather than as a division
  ring, so that its unit group scheme is formed with the ring structure only. This is the
  two-place trace identity restricted to the local models arising from a global division
  algebra, the situation of the global argument of Deligne–Kazhdan–Vignéras
  (*Représentations des algèbres centrales simples p-adiques*, 1984, §B.1). The statement is a
  definition; this module does not prove it.

* `divisionTwoPlaceIdentity_of_localModels hintegral hloc : DivisionTwoPlaceIdentityStatement`:
  the two-place character identity (with its universe parameters free) follows from
  `DivisionMatchingIntegralStatement` and `TwoPlaceLocalModelTraceIdentity`.

## Proof of `divisionTwoPlaceIdentity_of_localModels`

1. `divisionTwoPlaceIdentity_of_finiteOrder` reduces the statement to representations `B` whose
   scalar character has finite order.
2. For such `F`, `D`, `B`, the globalization of local division algebras
   (`twoPlaceDivisionGlobalization`) gives a number field `K`, a central division algebra `A` over
   `K` ramified exactly at two finite places `v ≠ w` (split at the infinite places), a third place
   `r`, and ring isomorphisms `e : K_v ≃ F` and `a : K_v ⊗[K] A ≃ D`. Both are homeomorphisms,
   and `a` is compatible with `e` on the scalars.
3. The local model `C = K_v ⊗[K] A`, with its module topology, is a central division algebra of
   dimension `n²` over `K_v`. The representation `B` pulled back along `a`
   (`divisionUnitsRingEquiv`) is irreducible and admissible, with scalar character `χ ∘ e` of finite
   order. It is equivalent to a representation `B₀` on a space in `Type`
   (`exists_small_divisionRepresentation`).
4. The hypothesis `hloc` at `K`, `A`, `v`, `w`, `r`, `C`, `B₀` gives
   `HasTwoPlaceTraceIdentity K_v C (n - 1) B₀`. Then
   `hasTwoPlaceCharacterIdentity_of_traceIdentityAt`
   (module `DivisionTwoPlaceTraceReduction`, using `DivisionMatchingIntegralStatement`) gives the
   two-place character identity for `B₀`.
5. `HasTwoPlaceCharacterIdentity.of_localModel` transports the identity along `e⁻¹`, `a⁻¹` and the
   equivalence of `B₀ ∘ a⁻¹` with `B` to the identity for `F`, `D`, `B`.
