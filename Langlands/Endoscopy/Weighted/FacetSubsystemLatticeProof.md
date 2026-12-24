# Restriction of tame coordinates, Lie lattices and leading terms (proof)

The module `Langlands.Endoscopy.Weighted.FacetSubsystemLatticeProof` proves
`Langlands.Endoscopy.Weighted.Facet.SubsystemLatticeStatement` (module
`Langlands.Endoscopy.Weighted.FacetSubsystem`) as the theorem
`Langlands.Endoscopy.Weighted.Facet.subsystemLatticeStatement`.

## Statement

Let `C : Chart R P` and `E : Chart S P` be split charts over the same tame grading
`P`, with `S ⊆ R` (proof `h`), and let `j : E.G ⟶ C.G` be a morphism of group
schemes such that `C.Restricts E h j` (module
`Langlands.Endoscopy.Weighted.FacetRestriction`). The proof uses only the field
`expand` of this hypothesis: for every geometric toral vector `X` and root
coefficients `z : S → K`, with `K` the separable closure of `F`,
`dj (E.expand (X, z)) = C.expand (X, insertRoots h z)`. Here `dj` is the
differential `Lie.targetMapLinear j K`, and `insertRoots h z` extends `z` by zero
on the roots of `R` outside `S`.

Then for all tame rational coordinates `f : C.Coordinates` and `b : E.Coordinates`
the conclusion `f.Restricts b h j` holds. For every rational Lie vector `X` of
`E.G`, writing `jX` for its image `Lie.targetMapLinear j F X`, this means:

1. `coords`: the coordinates `f.coords (jX)` are `((b.coords X).1,
   insertRoots h (b.coords X).2)`;
2. `lattice`: `jX ∈ f.lattice v d ↔ X ∈ b.lattice v d`, for every point `v` and depth
   `d`;
3. `strict`: `jX ∈ f.strict v d ↔ X ∈ b.strict v d`;
4. `leading`: for `X` in `b.lattice v d`, the leading term of `jX` for `f` is the
   leading term of `X` for `b`, with its root part extended by zero.

These are the comparisons of root inequalities and leading terms along a
same-torus subgroup, derived from J.-L. Waldspurger, *Endoscopie et changement de
caractéristique*, §2.3, Lemmas 2.3.1–2.3.2, and used in *Changement de
caractéristique pour les intégrales orbitales pondérées*, §§4.1 and 6.1 (see
`Langlands/Endoscopy/Weighted/FacetSubsystem.md`).

## Auxiliary results

* `insertRoots_comp`: for a map `φ` with `φ 0 = 0`, extension by zero commutes
  with applying `φ` coefficientwise. It is a case distinction on `a ∈ S`.
* `forall_insertRoots`: if a coordinatewise condition `p a` holds at `0` for each
  omitted root `a`, then `p` holds for all coordinates of `insertRoots h z` exactly
  when it holds for all coordinates of `z`. Here a retained root `a : S` is read in
  `R` through `Set.inclusion h`.
* `Chart.Restricts.coords_targetMap`: the first assertion above, `coords`.

## Proof of the coordinate comparison

Fix a rational vector `X` of `E.G`, with image `jX`.

1. The defining property `f.spec` of the coordinates `f` says that
   `C.expand` sends the tame coordinates of `jX`, included in `K`, to the extension
   of `jX` to `K`. Similarly `b.spec` says that `E.expand` sends the tame coordinates
   of `X` to the extension of `X` to `K`.
2. Apply the geometric differential `Lie.targetMapLinear j K` to `b.spec`. On the
   left, the field `expand` of `C.Restricts E h j` rewrites it as `C.expand` of the
   toral part of `X` and the root coordinates of `X` extended by zero. On the right,
   the differential of `j` commutes with extension of scalars from `F` to `K`. This
   is `lieKernelHomLinear_map j (Algebra.ofId F K) X` from
   `Langlands.GroupScheme.Lie.Functoriality`. The right side is therefore the
   extension of `jX` to `K`.
3. Both sides are values of `C.expand` at the same vector. Since `C.expand` is a
   linear equivalence, it is injective, so the arguments agree in `K`: the toral
   parts agree character by character, and the root coordinates of `jX` agree with
   those of `X` extended by zero.
4. The tame field `B.tameField` is an intermediate field of `F ⊆ K`, so its
   inclusion into `K` is injective (`Subtype.ext`), and `insertRoots_comp`
   (inclusion maps `0` to `0`) moves the inclusion out of the extension by zero.
   This gives the equality of tame coordinates.

## Proof of the lattice, strict and leading assertions

With the coordinates of `jX` rewritten by `coords_targetMap`, the descriptions
`Chart.Coordinates.mem_lattice` and `Chart.Coordinates.mem_strict` of the two
lattices are coordinatewise. They impose the same condition on the toral part
for `f` and for `b`, and on the root part they compare `insertRoots h (b.coords X).2`
with the bounds `rootDepth v d a`.

* For the weak lattice the condition at a root `a` is
  `rootDepth v d a ≤ P.graded.val (coordinate at a)`. For the strict lattice it is
  `rootDepth v d a < P.graded.val (coordinate at a)`. At an omitted root the
  coordinate is `0`, whose valuation is `⊤`, so both conditions hold there.
  `forall_insertRoots` reduces the condition on `R` to the condition on `S`. Here
  `rootDepth v d (Set.inclusion h a)` and `rootDepth v d a` are the same number
  `d - v (root a)`.
* The leading term (`Chart.Coordinates.leading`) reduces each coordinate in its
  graded piece. On the toral part the two reductions agree because the toral
  coordinates agree. At a retained root `a ∈ S` the root coordinate of `jX` is the
  coordinate of `X` at `a`, so the reductions agree. At an omitted root the root
  coordinate of `jX` is `0`, whose reduction is `0` (`map_zero`). That is the value
  of `insertRoots` there.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
