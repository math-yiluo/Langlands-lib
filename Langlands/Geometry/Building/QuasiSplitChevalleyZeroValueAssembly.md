# Affine roots and specialness at a quasi-split Chevalley point from zero root values

Lean module: `Langlands.Geometry.Building.QuasiSplitChevalleyZeroValueAssembly`.

## Setting

- `k` carries a surjective integer valuation `v` (`hv`) with henselian valuation ring (`hH`),
  and `K/k` is finite Galois.
- `B : IntegerValuationBuildingData v G` is building data with maximal split torus
  `B.i : B.S → G`.
- `P : GaloisCompatiblePinningData k K G` is a Galois-compatible pinning whose torus is a
  closed subgroup (`hjc`) representing the centralizer of `B.S` (`hj`). The factor
  `s : B.S → T` of `B.i` through that torus comes from `torusCentralizerFactor`.
- `o = B.chevalleyPoint hv hH P hj hjc` is the Chevalley point of `QuasiSplitChevalleyApartment`.
- The split Chevalley origin over `K` is `henselianSplitChevalleyOrigin hv hH P`, in the
  apartment `henselianChevalleyApartment hv hH P` of `T_K`.

The module reduces both clauses of `QuasiSplitChevalleyAffineRootsStatement` to one claim:
every restriction `a` of a simple root of the pinning has a zero root value at `o`, at `a` or
at `2a` (`KPApartmentData.HasZeroRootValue`, module `ApartmentZeroRootValue`). This follows
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Fact 6.5.1(1) and Proposition
6.4.11. A root group point of value zero at `o` gives a reflection fixing `o`. Such
reflections at the simple roots generate the Weyl group, and the values of `U_a(k)` at `o`
are the root-field values up to one shift, which the zero value fixes.

## Transport of affine roots

- `KPApartmentData.transportedRoots_affineRoots_transport e f h D`: the affine roots of a
  transported apartment class (`D.transport e f h`) are the transports of the affine roots
  (`mem_affineRoots_transport_iff`).
- `KPApartmentData.isSpecialPoint_transport_iff e f h D x`: specialness is preserved and
  reflected by this transport (`AffineRootSystem.isSpecialPoint_transportedRoots_iff`).
- `isSpecialPoint_henselianSplitChevalleyOrigin hv hH P`: the split Chevalley origin over `K`
  is special. It is the transport of the pinned Chevalley origin, which is special by part 2 of
  the published `splitChevalleyAffineRoots`.

## Specialness

- `IntegerValuationBuildingData.exists_relativeRoot_restrict_root P B hj hjc β`: the
  restriction `s_K ≫ β` of an absolute root `β` of `T_K` is the base change of a relative root.
  Restrictions of roots are nonzero (`root_restrict_ne_zero_of_torusCentralizer`), and
  relative roots are detected over `K` (`mem_roots_comp_iff`, `mem_roots_baseChange_iff`).
- `isSpecialPoint_chevalleyPoint_of_hasZeroRootValue hv hH P B hj hjc hZ`: assume every
  relative root `a` has a zero value at `o` at `a`, `2a` or `a/2`. Then `o` is special.
  - The published `isSpecialPoint_of_rootJumpDescent` reduces specialness of `o` to
    specialness of the split origin. It also needs, for every affine root `ψ` over `K` vanishing
    at the split origin and nonzero on the translations of `B.S`, a relative root with a point
    of value zero at `o` whose root form has the same kernel.
  - The derivative of `ψ` is an absolute root `β`. Its restriction is a relative root `a`
    (previous lemma, `rootForm_comp_torusFieldTranslationMap`).
  - The hypothesis gives a zero value at `a' ∈ {a, 2a, a/2}`, and proportional roots have the
    same kernel.

## Levels of R1 affine roots

- `rootOrbitFieldPoint_surjective'`: let `a` be a relative root without higher multiples. Every
  rational point of `U_a` is the root-field point `rootOrbitFieldPoint` of an element of the
  root field of `β`. The preimage of a point `g` is obtained in two steps:
  `RelativeRoot.rootPointLieEquiv` sends `g` to a Lie weight vector, and the inverse of the
  published equivalence `rootOrbitFieldWeightSpaceEquiv` sends that vector to the root field.
- `isMaximalTorus_pinningInclusion P B hj hjc`: the torus of the pinning is a maximal torus of
  `G`. It is its own centralizer (`torusCentralizer_le_of_factor`,
  `range_le_torusCentralizer`), split by `K` (`isMaximalTorus_of_torusCentralizer_eq`).
- `mem_affineRoots_iff_of_hasZeroRootValue hv hH P B hj hjc a h2 β hres hZ ψ hψ`. Let `a` be a
  relative root with `2a` not a relative root, `β` an absolute root over `a`, and `hZ` a zero
  value of `o` at `a`. Then an affine functional `ψ` with derivative `rootForm B.i a` is an
  affine root exactly when `ψ o ∈ v_β ℤ`, with
  `v_β = henselianValueStep hv hH (rootOrbitField k K P.inclusion β)`.
  1. The published `exists_torusFieldRestricted_value_rootOrbitFieldPoint` gives a constant
     `c`. On the root-field point of a nonzero `x`, the value at `o` is `ω(x) + c`, where `ω`
     is the henselian valuation of the root field.
  2. The nonzero values `ω(x)` form `v_β ℤ` (`henselianValueStep_spec`).
  3. The zero value at `a` gives `c ∈ v_β ℤ`.
  4. Forward direction: an affine root has a boundary point `g` at every point of the
     apartment (`exists_rootDepthBoundary_of_affineRoot`). So `ψ o` is a value
     `ω(x) + c ∈ v_β ℤ`.
  5. Converse: take `x` with `ω(x) + c = ψ o`. Its root-field point lies in the affine root
     group of `ψ` and not in the strict one. Since `U_{2a}` is trivial
     (`doubleRootGroupPoints`), the affine root group of `ψ` is not contained in the strict
     group plus `U_{2a}`. So `ψ` is an affine root.

## From simple roots to all roots

- `hasZeroRootValue_of_simple hv hH P B hj hjc hsimple0`. Assume every restriction `a` of a
  simple root of the pinning has a zero value at `a` or `2a`. Then so does every nondivisible
  relative root.
  1. Take the generic cocharacter `ξ` of `exists_genericCocharacter_simple_restrict`. Its
     simple relative roots are restrictions of simple roots, so each has a zero value.
  2. Each such zero value gives a normalizing point fixing `o` that acts by the reflection
     along the simple root (`HasZeroRootValue.exists_reflection`,
     `exists_reflection_of_two_smul`).
  3. Install these points in the reflection data `ofOppositeFactorPairs` at the simple roots
     (`RelativeRootReflectionData.update`).
  4. Apply `induction_simpleRelativeRoots`. Zero values are transported by normalizing points
     fixing `o` (`HasZeroRootValue.weylAction`), and the Weyl action commutes with doubling.
- `affineRoots_and_isSpecialPoint_of_simple hv hH P B hj hjc hsimple0`: the conclusion of
  `QuasiSplitChevalleyAffineRootsStatement` for this `B` and `P`, under the hypothesis
  `hsimple0` above.
  - Clause 1: for an R1 root `a` the zero value is at `a`, since `2a` is not a root. Then apply
    `mem_affineRoots_iff_of_hasZeroRootValue`.
  - Clause 2: apply `isSpecialPoint_chevalleyPoint_of_hasZeroRootValue`. A divisible root
    `a = 2c` has nondivisible `c`, because `4c` is not a root
    (`nsmul_not_mem_of_three_le`). The zero value of `c` is at `c = a/2` or at `2c = a`.
