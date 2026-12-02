# Distinct supercuspidal Mackey components from restricted B6, by induction on the degree

Module `Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicDistinctnessProof`,
namespace `Langlands.Global.Harris`. It proves
`Proposition48RestrictedCyclicDistinctnessStatement.{uF, uV}`. For a valid spaced
exact-stabilizer problem `Q`, assume that every such problem of smaller induction degree
has a solution with induced complex-place parameters. Then the restricted tower
comparison of Hecke components (`RestrictedTowerBaseChangeHeckeComponentStatement.{0, 0, uV, uV}`,
restricted B6) gives `Q.HasDistinctSupercuspidalMackeyComponents D` for every intermediate
field `D` of `L/E`.

The Library's `proposition48ExactStabilizerDistinctnessReduction` applies
`hasDistinctMackeyComponents_of_tower` with B6 and obtains the chain steps for
unitary data from Arthur–Clozel III.4.2(c). The proof here constructs the
steps from solutions of smaller problems.
Every constituent of either chain is a Mackey constituent supercuspidal above the
auxiliary place, as required by restricted B6.

## Results

- `Proposition48Problem.isSupercuspidalMackeyClass_arithmeticComap_of_eq` handles equal
  intermediate fields `K₁ = K₂` of `L/E` and a ring isomorphism `e : K₁ ≃ K₂` that is the
  identity on elements of `L`. The pullback along `e` of a class satisfying
  `IsSupercuspidalMackeyClass Q K₂` (module `HarrisProposition48MackeyCyclicStep`) satisfies
  `IsSupercuspidalMackeyClass Q K₁`.
- `Proposition48Problem.exists_supercuspidalMackeyChain` (the chain). Let `Q` be
  exact-stabilizer valid and spaced with the induction hypothesis `ih` as above, `D` an
  intermediate field, `Tw` a prime cyclic tower from `D` to `L`, and `T` a cuspidal
  realization over `D` with unitary central character whose class is a Mackey constituent of
  `a` and is supercuspidal at every place of `D` above `Q.Ps.v`. Then there is a chain `Dc`
  along `Tw` that is unitary, a successive weak base change, starts at the class of `T`, and
  whose constituents at every level `i` satisfy `IsSupercuspidalMackeyClass Q` at the level
  `Tw.level i` read as an intermediate field of `L/E`.
- `Proposition48Problem.hasDistinctSupercuspidalMackeyComponents_of_restrictedTower` uses
  restricted B6, validity, spacing and `ih` to give
  `Q.HasDistinctSupercuspidalMackeyComponents D`.
- `proposition48RestrictedCyclicDistinctness`: the statement, by the previous result.

## Proofs

*Pullback between equal fields.* After substituting `K₁ = K₂`, the isomorphism is the
identity, and `PositiveRankCuspidalClass.arithmeticComap_refl` concludes.

*The chain.* Let `G i` be `IsSupercuspidalMackeyClass Q` at level `i`. For a step
`i → i + 1` and a class `c` in `G i`, a Mackey constituent of some `b`, the step
`exists_supercuspidalMackeyWeakBaseChange` (module `HarrisProposition48MackeyCyclicStep`),
applied to the two levels as intermediate fields of `L/E`, gives a unitary weak base change
of `c` with all constituents in `G (i + 1)`. The step is Galois of prime degree by
`Tw.primeCyclic_step`, and the levels increase by `Tw.monotone_level`. The bottom level is
`D` (`Tw.bottom_eq`, `IntermediateField.restrictScalars_bot_eq_self`), and the bottom datum,
the pullback of the class of `T` along `Tw.bottomEquiv`, is in `G 0` by the first result and
unitary by `isUnitary_arithmeticComap_ofCuspidal`.
`exists_isobaricChain_of_step_of_forall_mem` (module `ConstituentTowerChain`) gives the
chain.

*The distinctness.* The proof follows `hasDistinctMackeyComponents_of_tower` with the chains
above.

1. Validity gives the normal closure `L` of `E'/E`, so `L/E` and `L/D` are Galois.
   The field `L` has one place above `Q.Ps.v`. The character `ξ` is conjugate inverse,
   hence unitary (`HeckeConjugateInverse.isUnitary_of_isConjugateInverse`). Harris's
   exact-stabilizer condition (4.12) gives the global condition `hParent` through
   `exactWeilStabilizer_iff_global`.
2. `Gal(L/E)` is solvable (`isSolvable_of_hasUniquePlaceAbove`), hence so is `Gal(L/D)`, and
   `L/D` has a prime cyclic tower `Tw` (`PrimeCyclicBaseChangeTower.nonempty_of_isSolvable`).
3. Let `a`, `a'` lie in different double cosets, `T`, `U` be Mackey constituents of `a`,
   `a'` with unitary central characters, `w` a place of `D` above `Q.Ps.v`, and `P`, `P'`
   spectral presentations of `T`, `U` with supercuspidal components at `w`. Since `D` has
   only one place above `Q.Ps.v` (`finitePlacesAbove_subsingleton`),
   `hasSupercuspidalComponent_iff` makes `T` and `U` supercuspidal at every place of `D` above
   `Q.Ps.v`. The chain result gives chains `Dc` from `T` and `Dc'` from `U`.
4. Right coset families `ρ`, `ρ'` for the Mackey fields come from
   `exists_isRightCosetFamily`, of length `r + 1` by the rank equation of weak induction.
   `IsobaricChain.endsAtHeckeFamily_of_isWeakAutomorphicInductionOf` (module
   `ConstituentTowerChain`), with the Library's `cuspidalArithmeticSpectralTransport`, shows
   that `Dc` and `Dc'` end at the conjugate families of the Mackey characters of `a` and `a'`.
   These are unitary by `isUnitary_conjugateNormFamily`.
5. A place `u` of `L` above `w` exists (`exists_place_above`) and is the only one, because
   `L` has one place above `Q.Ps.v`. Every constituent of either chain is supercuspidal at
   every place above `w` (each such place lies above `Q.Ps.v`), so both chains satisfy
   `IsSupercuspidalAbove w`. `not_sameFiniteComponentsAt` shows that the two conjugate
   families do not have the same components at `u`.
6. Restricted B6, applied to `Tw`, the two chains, `T`, `U`, the two families, `w`, `u`, and
   `P`, `P'` with their supercuspidal components at `w`, shows that the components of `P` and
   `P'` at `w` are not isomorphic.

The comparison only uses supercuspidality above `Q.Ps.v`. The predicate
`HasDistinctSupercuspidalMackeyComponents` also carries the conjugate-place
supercuspidality used in the prime branch.

## Source

M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
Invent. Math. 134 (1998), Proposition 4.8 and its proof, printed pp. 201–203. On p. 202
Harris obtains the cuspidal representations associated to the Mackey constituents by
induction. In the prime-orbit case on p. 203 he derives the distinctness of the
supercuspidal components at the auxiliary place from irreducibility of the auxiliary
local induction. See also the local base-change formula (4.6) on p. 201 and the
exact-stabilizer condition (4.12) on p. 204. Registered `harris-1998-local-langlands`.

The comparison through terminal Hecke families is the derived argument of this module.
Restricted B6 (`RestrictedTowerBaseChangeHeckeComponentStatement`) rests on J. Arthur
and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
formula*, Ann. of Math. Studies 120 (1989), Theorem III.5.1, pp. 212–213, and Theorem I.6.2,
p. 51. The induction hypothesis supplies the cuspidal Mackey constituents at the upper
fields. The Euler-polynomial comparison gives the chain steps that the earlier Library
reduction obtains from Theorem III.4.2(c).
