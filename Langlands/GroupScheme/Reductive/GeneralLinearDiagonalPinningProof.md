# `GL_r` has a split pinning in diagonal coordinates

Proof of `Langlands.GroupScheme.GeneralLinearDiagonalPinningStatement`
(module `Langlands.GroupScheme.Reductive.GeneralLinearDiagonalPinningStatement`):

```lean
theorem generalLinearDiagonalPinning : GeneralLinearDiagonalPinningStatement.{u}
```

For every field `k : Type u` and every `r : ℕ`, the theorem gives a split pinning `p` of
`GL_r = GeneralLinear.groupScheme (Fin r) (CommRingCat.of k)` and an additive isomorphism
`e : cocharacterLattice p.torus ≃+ (Fin r → ℤ)` with `GeneralLinear.IsDiagonalCoordinates p e`,
such that every simple root of `p.base` has coroot `e_a − e_{a+1}` for some `a` with
`a + 1 < r`. Here `e_a` is `Pi.single a 1`. The type of the theorem is exactly the
published statement, at every universe `u`, with no further hypothesis: the field and `r`
are arbitrary, and `r = 0` and `r = 1`, where there are no roots, need no separate case. Its
axioms are `propext`, `Classical.choice` and `Quot.sound`.

The auxiliary declarations are in the namespace
`Langlands.GroupScheme.GeneralLinear.DiagonalPinning`. Throughout, `𝔻` is the split torus
`splitTorus.commGroupScheme (Spec k) (ULift (Fin r))` and the pinned torus is the diagonal
torus `GeneralLinear.diagonalTorus (Fin r) (CommRingCat.of k) : 𝔻 ⟶ GL_r`. The coordinates
are the Library's `GeneralLinear.cocharacterCoordEquiv (Fin r) k : cocharacterLattice 𝔻 ≃ₗ[ℤ]
(Fin r → ℤ)` and `GeneralLinear.characterCoordEquiv (Fin r) k`.

## The root datum

The Library's module `Langlands.GroupScheme.Reductive.RootDatum` defines the explicit root
datum `GeneralLinear.rootDatum (Fin r) k` of the diagonal torus. Its index type is
`{p : Fin r × Fin r // p.1 ≠ p.2}`: the index `(a, b)` has root `e_a^* − e_b^*`
(`characterCoordEquiv_rootDatum_root`) and coroot `e_a − e_b`
(`cocharacterCoordEquiv_rootDatum_coroot`). The module
`Langlands.GroupScheme.Reductive.GeneralLinearRootDatumProof` proves that it is the root
datum of the diagonal torus (`isRootDatumOf_rootDatum`) and that it is reduced
(`rootDatum_isReduced`).

A split pinning needs an index type in universe `u`, while this index type lives in
universe `0`. So `rootDatumULift k r` reindexes the same root datum along
`Equiv.ulift.symm`, with Mathlib's `RootPairing.map` and identity maps on the character and
cocharacter lattices. Roots and coroots are unchanged (`rootDatumULift_root`,
`rootDatumULift_coroot`, both by `rfl`), so are the pairing (`rootDatumULift_toLinearMap`)
and the reflections (`rootDatumULift_reflection`). From this:

- `isRootDatumOf_rootDatumULift`: the reindexed root datum is the root datum of the diagonal
  torus. The set of roots is the same, and each reflection is realized by the same
  normalizing point as for `GeneralLinear.rootDatum`.
- `rootDatumULift_isReduced`: it is reduced.
- `cocharacterCoordEquiv_coroot`: the coroot of `(a, b)` has coordinates `e_a − e_b`.
- `root'_rootDatumULift`: the root of `(a, b)` takes the value `y_a − y_b` on a cocharacter
  whose coordinates are `y`. This follows from `latticePairing_coord`, which says that the
  pairing is the dot product in coordinates, and `sum_rootCoord_mul`.

Using the explicit root datum, rather than an abstract one obtained from an existence
theorem, makes both coordinate formulas available directly.

## The base

`regularCochar k r` is the cocharacter with coordinates `a ↦ r − a`. By `root'_rootDatumULift`
the root of `(a, b)` pairs with it to `b − a` (`root'_regularCochar`), which is never zero
(`root'_regularCochar_ne_zero`). The Library's
`Langlands.LinearAlgebra.RootDatumCoweightFace.exists_base_support`, applied to the reduced
root datum and this regular cocharacter, gives a base `B` whose support is Mathlib's
`IsAddIndecomposable.baseOf` of the roots for the linear form `⟨-, regularCochar k r⟩`. These
are the roots that are positive for the form and are not a sum of two positive roots.

`val_snd_eq_of_mem_baseOf`: every index `(a, b)` in this support has `b = a + 1`. Positivity
gives `a < b`. If `b ≠ a + 1`, put `z = a + 1`. Then `(a, z)` and `(z, b)` are indices with
positive pairings `1` and `b − a − 1`, and comparing coordinates (`characterCoordEquiv` is
injective) gives `root(a, b) = root(a, z) + root(z, b)`. By indecomposability one of these
two roots is `0`, contradicting `RootPairing.ne_zero`.

`exists_base` collects this: the reindexed root datum has a base all of whose simple indices
`(a, b)` have `b = a + 1`.

## The pinning

`splitPinning k r B` is the split pinning of `GL_r` built from:

- reductivity: `isConnectedReductive_generalLinear k (Fin r)` (module
  `Langlands.GroupScheme.Reductive.GeneralLinear`);
- the torus `𝔻`, split by `isSplitTorus_splitTorus`;
- the inclusion `GeneralLinear.diagonalTorus (Fin r) (CommRingCat.of k)`, maximal by
  `isMaximalTorus_diagonalTorus k` (module `Langlands.GroupScheme.Reductive.GeneralLinearMaximal`);
- the root datum `rootDatumULift k r`, with `isRootDatumOf_rootDatumULift` and
  `rootDatumULift_isReduced`;
- the base `B`;
- the simple-root vectors from the Library's `RootPinning.ofSplitMaximalTorus` (module
  `Langlands.GroupScheme.Reductive.RootPinningFromSplitTorus`).

## The diagonal formula

`diagonal_formula`: for a cocharacter `y` of `𝔻` and a unit `a`, the point `y(a)`, mapped to
`GL_r(k)` by the diagonal torus and read as a matrix by `GeneralLinear.rationalPointsEquiv`,
is `diag(a^{m_1}, …, a^{m_r})` with `m = cocharacterCoordEquiv (Fin r) k y`.

The proof unfolds `TorusSymbol.cocharacterPoint y a` as the point
`g ≫ (groupHom y) ≫ (diagonalTorus)` of `GL_r`, where `g` is the rational point of `𝔾_m`
with value `a`, and `rationalPointsEquiv` as `pointsEquiv` followed by `glRingEquiv` of
`globalSectionsEquiv`. Then:

1. `GeneralLinear.pointsEquiv_diagonalTorus` turns the point into
   `diagonalTorusUnits` of the split-torus point `g ≫ groupHom y`.
2. `splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm` (module
   `Langlands.GroupScheme.Torus.Lattice`), applied to the coordinates of `y`, shows that the
   `i`-th unit of that split-torus point is `u^{m_i}`, where `u` is the unit attached to `g`.
3. `Gm.affinePointsEquiv` is inverse to the choice of `g`, so `u` corresponds to `a` under
   `globalSectionsEquiv`. Entrywise (`glRingEquiv_apply`, `coe_diagonalTorusUnits`), the
   diagonal entries are then `a^{m_i}` by `map_zpow`, and the off-diagonal entries are `0`.

## The statement

`exists_diagonalPinning k r` takes the base `B` of `exists_base`, the pinning
`splitPinning k r B` and `e = cocharacterCoordEquiv (Fin r) k` (as an additive equivalence).
The three conditions of `IsDiagonalCoordinates` are:

1. the diagonal formula, by `diagonal_formula`;
2. for each index `(a, b)`: `a ≠ b`, the coroot is `e_a − e_b` by `cocharacterCoordEquiv_coroot`,
   and the root pairs with `y` as `e(y)_a − e(y)_b` by `root'_rootDatumULift`;
3. for `a ≠ b`, the difference `e_a − e_b` is the coroot of the index `(a, b)` itself.

For a simple index `(a, b)`, `exists_base` gives `b = a + 1`, hence `a + 1 < r`, and the coroot
is `e_a − e_{a+1}`. `generalLinearDiagonalPinning` applies `exists_diagonalPinning`.

## Sources

This is the classical description of `GL_n` with its diagonal torus `D_n` in J. S. Milne,
*Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*, Cambridge
Studies in Advanced Mathematics 170, Cambridge University Press (2017), registered as
`milne-2017-algebraic-groups`:

- Example 17.88, printed p. 380 (PDF p. 396): `D_n` is a maximal torus of `GL_n`.
- Example 21.6, printed p. 426 (PDF p. 442): the roots are `α_ij = χ_i − χ_j` for `i ≠ j`.
- Example 21.16, printed pp. 430–431 (PDF pp. 446–447): the coroot of `α_ij` is
  `t ↦ diag(1, …, t, …, t^{−1}, …, 1)`, with `t` in place `i` and `t^{−1}` in place `j`.
- Example 21.40, printed p. 436 (PDF p. 452): the Weyl group is `S_n`, permuting the
  diagonal entries.

The simple roots `χ_a − χ_{a+1}`, attached to the upper triangular Borel subgroup, are
obtained here from the regular cocharacter `a ↦ r − a`, as the positive roots that are not
sums of two positive roots. The Lean construction is derived for the Library: it reuses
the Library's explicit root datum `GeneralLinear.rootDatum`, reindexed into universe `u`, and
the Library's base and pinning constructions named above.
