# Split pinnings of `GL_r` in diagonal coordinates: statement

This module defines the predicate `Langlands.GroupScheme.GeneralLinear.IsDiagonalCoordinates`
and the proposition `Langlands.GroupScheme.GeneralLinearDiagonalPinningStatement` (universe
parameter `u`). The proposition is a statement only: this module does not prove it, and it adds
no axiom.

Its purpose is to name the standard coordinates `Y ≅ ℤ^r` on the cocharacter lattice `Y` of a
split pinning of the general linear group, attached to an actual pinning (`SplitPinning`) rather
than to an abstract root datum. Explicit formulas for covering groups of `GL_r`, for instance the
quadratic forms on `Y` that describe the Kazhdan–Patterson covers, are written in these
coordinates.

## The predicate `IsDiagonalCoordinates`

Let `k` be a field, `r` a natural number, `p : SplitPinning (GeneralLinear.groupScheme (Fin r)
(CommRingCat.of k))` a split pinning of `GL_r` over `Spec k`, and `e : cocharacterLattice p.torus
≃+ (Fin r → ℤ)` an additive isomorphism. Write `e_1, …, e_r` for the standard basis of `ℤ^r`
(`Pi.single a 1`) and `y_a = e(y)_a` for the coordinates of a cocharacter `y`.
`IsDiagonalCoordinates p e` is the conjunction of three conditions.

1. **Diagonal formula.** For every cocharacter `y` of the pinned torus and every unit `a ∈ kˣ`,
   the rational point `y(a)` of the torus (`TorusSymbol.cocharacterPoint y a`), mapped into
   `GL_r(k)` by the pinning's inclusion (`rationalPoints.map p.inclusion`) and read as a matrix
   by `GeneralLinear.rationalPointsEquiv`, is the diagonal matrix
   `diag(a^{e(y)_1}, …, a^{e(y)_r})` (powers taken in `kˣ`, with integer exponents).
2. **Roots and coroots.** For every root index `j` of `p.rootDatum` there are `a ≠ b` in
   `Fin r` such that the coroot is `e(α_j^∨) = e_a − e_b` (`Pi.single a 1 − Pi.single b 1`)
   and the root pairs with every cocharacter `y` as `⟨α_j, y⟩ = e(y)_a − e(y)_b`
   (`p.rootDatum.root' j y`, the root as a functional on `Y` through the pairing of the
   pinning's root datum).
3. **Every difference is a coroot.** For all `a ≠ b` in `Fin r` some root index `j` has
   `e(α_j^∨) = e_a − e_b`.

In condition 2 the same pair `(a, b)` serves for the root and its coroot, as it must, since
`⟨α_j, α_j^∨⟩ = 2`. The reflection `s_j(y) = y − ⟨α_j, y⟩ α_j^∨` then acts on `ℤ^r` as the
transposition of the coordinates `a` and `b`, so the Weyl group acts on these coordinates by
permutations. Conditions 2 and 3 together say that `e` maps the coroots exactly onto the
differences `e_a − e_b` (`a ≠ b`), with matching roots `y ↦ y_a − y_b`. Since a difference
`e_a − e_b` with `a ≠ b` determines the pair `(a, b)`, every transposition of two coordinates is
then the reflection of a root, and the Weyl group acts on `ℤ^r` as the whole symmetric group
`S_r`.

### What the conditions determine

Condition 1 requires the pinned torus to satisfy the standard formula `y(a) = diag(a^{e(y)_i})`
for the cocharacters of the diagonal torus `D_r`, on `k`-points only. It compares the images
in `GL_r(k)` of the rational points `y(a)`, `a ∈ kˣ`, with diagonal matrices. Conditions 2 and 3
describe the actual root datum of the pinning in the lattice coordinates `e`. No condition says
that the pinned torus is `D_r` as a subgroup scheme of `GL_r`. How much they determine depends
on the field.

- **The torus, when `k` has more than two elements.** Then condition 1 places the pinned torus
  on the diagonal. Choose a unit `a ≠ 1`. For the cocharacter `y` with `e(y) = e_i`, the point
  `y(a)` maps to `diag(1, …, a, …, 1)`, with `a` in place `i`. The pinned torus is commutative,
  so its image in `GL_r` centralizes these points for every `i`. Since `1 − a` is a unit, a
  matrix that commutes with all of them is diagonal. So the pinning's inclusion factors through
  `D_r`, and since the pinned torus is maximal, its image is `D_r`. This module does not prove
  this.
- **The coordinates, over an infinite field.** For a fixed pinning `p`, condition 1 determines
  `e`. If `e` and `e′` both satisfy it, then `a^{e(y)_i − e′(y)_i} = 1` for every unit `a`. A
  nonzero integer `m` has `a^m ≠ 1` for some unit `a`, because the polynomial `X^m − 1` (or
  `X^{−m} − 1`) has only finitely many roots. So `e(y)_i = e′(y)_i`.
- **The coordinates, over a finite field `𝔽_q`.** The unit group is cyclic of order `q − 1`, so
  condition 1 fixes each coordinate `e(y)_i` only modulo `q − 1`. Over `𝔽₂` the unit group is
  trivial, every matrix `y(1)` is the identity, and condition 1 holds for every pinning and
  every `e`.

So over `𝔽₂`, the three conditions together with the simple-coroot clause of the statement
below fix neither the pinned torus nor `e`. They allow a pinning whose torus is conjugate to
`D_r` but different from it. Two examples over `𝔽₂` with `r = 2`:

- Let `p` be a pinning with torus `D₂` and standard coordinates `e`, and transport it along the
  inner automorphism given by the shear `g = [[1, 1], [0, 1]]` (`SplitPinning.mapGroupIso`
  applied to `GroupScheme.innerIso`). The transported pinning has the same torus, root datum
  and base, so the same `e` still satisfies all the conditions. Its inclusion is that of `p`
  followed by conjugation by `g`, with image `g D₂ g^{−1}`, which is a different subgroup. Over
  `𝔽₄`, for `t ≠ 0, 1`, the point `g diag(t, 1) g^{−1} = [[t, t + 1], [0, 1]]` is not diagonal.
- Keep the pinning with torus `D₂` and replace the standard coordinates `(x₁, x₂)` by
  `(−x₂, −x₁)`. The coroot `e_1 − e_2` keeps its coordinates `(1, −1)`, and its root is still
  `y ↦ y_1 − y_2`; the same holds for the opposite pair. So the conditions still hold with a
  different `e`.

### Why the roots and coroots are stated separately

Formulas written in these coordinates, such as quadratic forms on `Y` in terms of the `y_i`,
need the roots and coroots to be the classical ones and the Weyl group to act as `S_r` by
permuting coordinates. By the previous section, condition 1 alone does not force this over a
finite field, so conditions 2 and 3 require it over every field. They record the classical
computation of the roots and coroots of `GL_r` with its diagonal torus (Milne, Examples 21.6 and
21.16); this module proves no implication among the three conditions.

The coroot clause alone would not suffice. Over `𝔽₂` and `𝔽₃` every unit satisfies `a² = 1`, so
changing a coordinate of `e(y)` by an even integer does not affect condition 1. The map
`φ(y) = y − 2(Σ_i y_i) e_1` is an automorphism of `ℤ^r` (it is its own inverse); it changes only
the first coordinate, by an even integer, and it fixes every difference `e_a − e_b`. Hence if
`e` satisfies condition 1, the coroot clause of condition 2 and condition 3, so does `φ ∘ e`.
But for `r ≥ 2` the
reflection that acts as the transposition `τ` of the coordinates `1` and `2` in the coordinates
`e` acts as `y ↦ τ(y) + 2(Σ_i y_i)(e_1 − e_2)` in the coordinates `φ ∘ e`, which is not a
permutation of coordinates. The root clause excludes `φ ∘ e`: in these coordinates the root of
that reflection is `y ↦ y_1 − y_2 − 2 Σ_i y_i`, not a difference of two coordinates.

Condition 3 is needed because conditions 1 and 2, read as conditions on `p` and `e`, only place
the coroots among the differences `e_a − e_b`. The reflections are then transpositions, but
they need not generate `S_r`: if only the differences within two complementary blocks of
coordinates occurred, they would generate the product of the two symmetric groups of the
blocks, and if there were no roots, the trivial group. For an actual pinning of `GL_r` every
difference does occur, since the root datum of `GL_r` has a root for each pair `a ≠ b`, but
deducing this from conditions 1 and 2 means identifying the root datum of the pinning with the
classical one. Condition 3 records it directly, so the conditions identify the Weyl group, acting
on `ℤ^r`, with `S_r`.

## The statement `GeneralLinearDiagonalPinningStatement`

For every field `k : Type u` and every natural number `r`, with no further hypothesis on `k` or
`r`, the general linear group scheme `GL_r = GeneralLinear.groupScheme (Fin r) (CommRingCat.of
k)` has a split pinning `p` together with an additive isomorphism `e : Y → ℤ^r` such that

- `IsDiagonalCoordinates p e` holds, and
- every simple root `j` of the pinning's base (`j ∈ p.base.support`) has coroot
  `e(α_j^∨) = e_a − e_{a+1}` for some `a : Fin r` with `a + 1 < r`.

So, in the coordinates `e`, the base of the pinning is the standard base, up to the numbering
of the simple roots: the simple coroots are adjacent differences. For `D_r` this is the base
that the upper triangular Borel subgroup gives.
The statement does not assert that every adjacent difference occurs. Mathematically this
follows, since a base of the root system of type `A_{r−1}` has `r − 1` elements and distinct
roots have distinct coroots, but it is not part of the proposition.

For `r = 0` and `r = 1` the group has no roots, there are no pairs `a ≠ b`, the base is empty,
and only the diagonal formula has content.

`SplitPinning` is the Library's notion of a pinning: a split maximal torus with its actual root
datum (`IsRootDatumOf`: roots and coroots of the group), a base, and nonzero simple-root vectors
in the Lie algebra. The statement is therefore about the actual root datum of `GL_r`. The pinning
carries its own torus, and the statement does not say that this torus is `D_r`. The three
conditions of `IsDiagonalCoordinates` compare it with `D_r` in two ways only: the cocharacter
formula on `k`-points, and the coordinate description of the root datum in the lattice. Over
`𝔽₂` this allows a torus different from `D_r` (see "What the conditions determine").

## Mathematical origin

This is the classical description of the root datum of `GL_r` with its diagonal torus `D_r`, in
J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
Cambridge Studies in Advanced Mathematics 170, Cambridge University Press (2017), registered as
`milne-2017-algebraic-groups`:

- Example 17.88, printed p. 380 (PDF p. 396): `D_n` is a maximal torus of `GL_n`, being its own
  centralizer.
- Example 21.6, printed p. 426 (PDF p. 442): `X(D_n) = ⊕ ℤ χ_i` with `χ_i(diag(t_1, …, t_n)) =
  t_i`; the roots are `α_ij = χ_i − χ_j` (`i ≠ j`), with root spaces `k E_ij`.
- Example 21.16, printed pp. 430–431 (PDF pp. 446–447): the coroot of `α_ij` is
  `t ↦ diag(1, …, t, …, t^{−1}, …, 1)`, with `t` in place `i` and `t^{−1}` in place `j`, and the
  reflection of `α_12` swaps the first two diagonal entries.
- Example 21.40, printed p. 436 (PDF p. 452): the Weyl group is `S_n`, acting on `D_n` by
  permuting the diagonal entries.

Writing `e_1, …, e_r` for the cocharacters `t ↦ diag(1, …, t, …, 1)` of `D_r`, every cocharacter
`y = Σ m_i e_i` acts by `y(a) = diag(a^{m_1}, …, a^{m_r})`, the root `χ_a − χ_b` pairs with `y`
as `m_a − m_b`, its coroot is `e_a − e_b`, and the Borel subgroup of upper triangular matrices
gives the simple roots `χ_a − χ_{a+1}` with coroots `e_a − e_{a+1}`. By Example 21.40,
conjugation by a permutation matrix permutes the diagonal entries and so renumbers the
coordinates; requiring the simple coroots to be the adjacent differences `e_a − e_{a+1}` singles
out the numbering adapted to the upper triangular base.

The Lean formulation is derived from this description. The statement chooses a split pinning
existentially in place of the diagonal torus, and requires of it, in the coordinates `e`, the
formulas above: the cocharacter formula on `k`-points (condition 1) and the root and coroot
formulas in the lattice (conditions 2 and 3). The pinning with torus `D_r`, the standard
coordinates and the upper triangular base is the model of these requirements. The requirements
do not say that the chosen torus is `D_r`, and over `𝔽₂` a conjugate torus also satisfies them. The
Library proves the corresponding facts for the diagonal torus itself
in `generalLinearRootDatum`, the proof of `GeneralLinearRootDatumStatement`: the diagonal torus
`GeneralLinear.diagonalTorus` is maximal, its roots are the characters `e_i − e_j`, and
`GeneralLinear.rootDatum n k` is its reduced root datum.
