# Strong multiplicity one for cuspidal realizations of `GL_(r+1)`: proof

`Langlands.Global.cuspidalStrongMultiplicityOne`, in the module
`Langlands.Global.Factors.CuspidalStrongMultiplicityOneProof`, proves
`Langlands.Global.CuspidalStrongMultiplicityOneStatement.{u, uQ}` and keeps
every hypothesis and both universes of the statement.
[Target statement](CuspidalStrongMultiplicityOneStatement.md)

The statement is Getz–Hahn's Theorem 11.7.2, here for actual cuspidal
realizations `T`, `T'` of `GL_(r+1)` over a number field `F`, with spectral
presentations `P`, `P'` whose finite local components are irreducible and
admissible. If `localClass P h v = localClass P' h' v` at every finite place
`v` outside a finite set `S`, then `T.isoClass = T'.isoClass`: the two
realizations are equivalent as full operator realizations. Nothing is assumed
at the infinite places.

## The Lean proof

The proof is one term:

```lean
cuspidalStrongMultiplicityOne_of_pairPole CuspidalPairPoles.cuspidalPairPole
```

- `Langlands.Global.cuspidalStrongMultiplicityOne_of_pairPole`
  (module `Langlands.Global.Factors.CuspidalStrongMultiplicityOnePoleReduction`)
  proves `CuspidalStrongMultiplicityOneFromPairPole.{u, uQ}`, the implication
  `CuspidalPairPoleStatement.{u, uQ} → CuspidalStrongMultiplicityOneStatement.{u, uQ}`.
  [Reduction](CuspidalStrongMultiplicityOnePoleReduction.md)
- `Langlands.Global.CuspidalPairPoles.cuspidalPairPole`
  (module `Langlands.Global.Factors.CuspidalPairPoleProof`) proves
  `CuspidalPairPoleStatement.{u, uQ}`. This is Getz–Hahn's Theorem 11.7.1 for
  cuspidal realizations trivial on the split centre: the completed pair
  L-function has at most simple poles at `0` and `1`, and has them exactly for an
  equal-rank contragredient pair. [Pair pole theorem](CuspidalPairPoleProof.md)

Both universes are passed unchanged, so the theorem has exactly the type of the
target statement.

## The route of the reduction

All the mathematical work is in the reduction and in the pair pole theorem. The
reduction runs as follows.

1. **Central characters.** The central character `ω` of `T` is unique. Equality
   of the local classes outside `S` makes `ω` the central character of `T'` too
   (`CuspidalCommonSplitCentreTwist.hasCentralCharacter_of_localClass_eq`). An
   intertwiner of two local components carries the scalar action of `ω`, and a
   closed subgroup of the ideles that contains the principal ideles and the
   local groups outside a finite set is the whole idele group.
2. **Common twist.** One Hecke character `χ`
   (`CuspidalCommonSplitCentreTwist.exists_common_splitCentre_twist`) makes the
   split centre act trivially on both determinant twists. The twisted
   presentations `P.heckeDeterminantTwist χ` and `P'.heckeDeterminantTwist χ`
   keep irreducible admissible components and the local class equalities
   outside `S`. An equivalence of the twisted realizations transports back to
   `T` and `T'` (`CuspidalCommonSplitCentreTwist.isoClass_eq_of_twist_eq`).
   It therefore suffices to treat realizations trivial on the split centre.
3. **The contragredient.** Let `D` be the conjugate of the second realization.
   It realizes the contragredient of `T'`
   (`RankinSelbergGlobal.SelfPair.conjugate_isContragredientOf`), and
   `cuspidalContragredientPresentationExistence` gives it a spectral
   presentation `Pd` with irreducible admissible components.
4. **The nondual case.** Suppose the two realizations are inequivalent. If `T`
   realized the contragredient of `D`, the contragredient of `D` would be both
   `T` and `T'`, and uniqueness of the contragredient would make `T` and `T'`
   equivalent. So the pair `(T, D)` is not contragredient. The pole statement,
   applied to `(T, D)`, then gives a completed L-function with no pole at `0`
   or `1`. Clearing the finitely many omitted finite Euler denominators and the
   archimedean denominators yields an entire function that equals the partial
   Euler product of `(P, Pd)` on a right half-plane
   (`cuspidalNondualPartialEulerContinuation_of_pairPole`). The archimedean
   denominators are entire, so no regularity of the archimedean pair factors at
   `s = 1` is needed.
5. **Comparison of Euler factors.** Enlarge `S` by the exceptional sets of `P`,
   `P'` and `Pd`. At each remaining place, equality of the local classes gives
   an equivalence of the local components of `P` and `P'`. Spherical spectra
   are transported along it, and spherical spectrum uniqueness
   (`Unramified.sphericalSpectrumUniqueness`) gives equal Satake eigenvalues.
   So the partial Euler products of `(P, Pd)` and of `(P', Pd)` coincide, and
   the latter would also have an entire continuation.
6. **The self-pair obstruction.** `CuspidalSelfPairAssembly.not_exists_entire_selfPair`
   proves that the partial self-pair Euler product of `(P', Pd)` has no entire
   continuation. On a right half-plane the product is the exponential of a
   Dirichlet series with nonnegative coefficients. By Landau's theorem an
   entire continuation would make this series converge on a half-plane
   containing `s = 0`. At one place outside the enlarged set, the exponential of
   the local series would then invert the local Euler polynomial at `s = 0`.
   But that polynomial vanishes there, because the contragredient Satake
   multiset contains the inverse of each Satake eigenvalue. This contradiction
   shows that the twisted realizations are equivalent.

## Relation to the published proofs

Getz–Hahn derive Theorem 11.7.2 from Theorems 11.5.2 and 11.7.1 and leave the
proof as Exercise 11.6. Their argument compares the poles at `s = 1` of the
completed `L(s, π × π'^∨)` and `L(s, π' × π'^∨)`, and uses Theorem 11.5.2 to
know that the local factors at the finitely many exceptional places, including
the infinite places, are holomorphic and nonzero at `s = 1`. The proof here
shares the first steps of that route: the equality of central characters, the
common twist that makes both realizations trivial on the split centre, the
contragredient and Theorem 11.7.1. It then argues with partial Euler products
instead of poles at `s = 1`: the nondual completion is entire, and the
self-pair partial product is ruled out by Landau's theorem on Dirichlet series
with nonnegative coefficients, which is the positivity argument of
Jacquet–Shalika, Theorem (5.3). In this way the archimedean case of Theorem
11.5.2 is not used.

## Provenance

"p." is the printed page and "PDF" the one-based page of the registered file.

- J. Getz and H. Hahn, *An Introduction to Automorphic Representations, with a
  view toward trace formulae* (2024), `getz-hahn-2024-automorphic-representations`.
  Theorem 11.7.2 (strong multiplicity one) and Theorem 11.7.1 (poles of
  Rankin–Selberg L-functions), p. 309 (PDF p. 320); the reduction to
  realizations trivial on `A_GLn` precedes Theorem 11.7.1 on the same page;
  Exercise 11.6, p. 314 (PDF p. 325); Theorem 11.5.2, p. 305 (PDF p. 316).
- H. Jacquet and J. Shalika, *On Euler products and the classification of
  automorphic representations I*, Amer. J. Math. 103 (1981), 499–558,
  `provided-6d5abbbab517cf7269b6ab243e0d7a101940980b658f88cb722e13748f802ad4`
  (printed page = PDF page + 498). Theorem (4.8), p. 552 (PDF p. 54), and
  Corollary (4.10), p. 553 (PDF p. 55), state the theorem with conclusion
  `π ≃ π'`. Theorem (5.3), equations (1)–(3), p. 556 (PDF p. 58), gives the
  logarithmic series used by the self-pair obstruction.
