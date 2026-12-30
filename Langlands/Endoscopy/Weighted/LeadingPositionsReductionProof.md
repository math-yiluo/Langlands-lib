# Finite localization at a toral leading element

`LeadingPositions.leadingPositions_of_inputs` proves
`LeadingPositionsReductionStatement`. It derives `LeadingPositionsStatement`
from rational descent of positions and comparison of paired apartments.
Fix the data in `Langlands.Endoscopy.Weighted.LeadingPositions`.
These include normalized charts `C` over `F` and `E` over `L`
with a common transport `t`, paired transporters `g`, `g'` in the subsystem
charts `M`, `M'`, the changed charts `C' = C.rechart (g ≫ i)` and
`E' = E.rechart (g' ≫ j)` realizing `s`, the subgroup charts `H ⊆ C'` and
`H' ⊆ E'` with maximal apartments realizing `u`, leading orbits for `(z, x)` and
`(z', x')`, coordinates `f, b, f', b'` and full compact subgroups `K`, `K'`.

## Route

Apply `PositionList.exists_paired` to a relation `Rel` on the rational points
of the two ambient groups. The condition `Rel n n'` means that there are a
position `w` and an additive map `τ : u.grade w d →+ t.grade v d` with
`s.Admissible w d`, `LeadingMove f b a K.K (g ≫ i) n τ` and
`LeadingMove f' b' a' K'.K (g' ≫ j) n' τ`.

Choosing `w` and `τ` for each index of the resulting pair of lists gives the
conclusion. The four hypotheses of `exists_paired` are proved as follows.

### Finiteness

`finite_pieces` shows that the elements `n` with `n⁻¹ • z` in the lattice
`f.lattice v d` meet only finitely many double cosets `positionPiece`. The orbit of
`z` is closed, since `z` is toral in the changed chart and hence semisimple
(`Chart.IsToralVector.semisimple`, `RationalLie.closed_orbit_semisimple_local`).
Its stabilizer is the image of the rational points of `H`, because the
centralizer of `z` is represented by `a` (`stabilizer_eq_range`). Also, `K` is open and
the lattice is compact (`latticeTopology`). The lemma `space_properties` in
`LeadingConvergence` gives the Hausdorff and locally compact topology on the
rational Lie algebra. Thus `PositionList.finite_of_closed` applies.
Every `n` in the domain of `Rel` satisfies `n⁻¹ • z ∈ f.lattice v d`. By
`mem_lattice_iff_bound` this is the split bound of the toral vector
`C'.expand (Z₀, 0)` at `w` and `d`, which holds since all coordinates of `Z₀`
have valuation at least `d` (`toral_bound`, from the `ToralLeading` part of the
leading pair).

### Covering

For `n` with `n⁻¹ • x ∈ f.lattice v d`, `cover` gives representatives
`n₁` and `n₂` with a common equivalence of the ambient grades. It also
shows that `n` lies in the double coset of `n₁`.

1. In `exists_translate`, `Coordinates.splitBound_iff` shows that the geometric
   vector of `n⁻¹ • x` satisfies the split bound at `v` and `d`. Write `g₀` for
   `g ≫ i` and `h₁` for the image of the geometric centralizer element from
   `LeadingOrbit.toral`. The geometric vector of `x` is the conjugate of the
   toral sum `C.expand (Z₀ + X₀, 0)` by `h₁ g₀`. Write `q = g₀⁻¹ h₁⁻¹ n`
   after base change of `n`. Then `leadingAbsolute_of_normalized` gives a geometric `h`
   centralizing `C.expand (Z₀, 0)` with `h⁻¹ q` in the split stabilizer of `v`.
   Conjugating back, the element `(g ≫ i) h⁻¹ (g ≫ i)⁻¹ h₁⁻¹` centralizes the
   geometric vector of `z`, so it comes from a geometric point `a₁` of `H`
   (`geometric_centralizer`). Thus a subgroup translate of `n` preserves all
   split bounds of the changed apartment at `v`.
2. `FacetPositionDescentStatement` turns this into a rational point `m` of `H` and
   a position `w` with `s.Admissible w d` such that `map a m * n` carries `v` to
   `w`.
3. `FacetAcrossStatement` gives representatives `n₁` and `n₂` carrying `v`
   to `w` in the two fields. Their inverse adjoint actions pull the grades
   back from the changed charts at `w` to the original charts at `v`.
   Both induce the same additive equivalence `σ : s.grade w d ≃+ t.grade v d`.
4. `n₁` and `map a m * n` both carry `v` to `w`, so they have the same double coset
   (`piece_eq_iff_carries` with the identity), and `n` lies in it.

The same lemma covers the second field after `Chart.PairedTransporters.symm`
exchanges the paired transporters.

To obtain `Rel n₁ n₂`, the local lemma `mk` constructs both `LeadingMove`
witnesses. The `carries` field comes from step 3. For the grade field, first
include `u.grade w d` in `s.grade w d` by `hu.includeGrade w d`, preserving
the toral part and extending the root coordinates by zero. Then apply `σ`
to land in `t.grade v d`. Thus both fields use the same additive map
`τ = σ.toAddMonoidHom.comp (hu.includeGrade w d)`.

In the first field, `coordinatesStatement` provides coordinates on `C'`.
By `subsystemLatticeStatement` they restrict to those on `H`, so the
differential of `a` pulls the lattice on `C'` back exactly to the subgroup
lattice and induces the inclusion on leading terms. `GradeEmbedding.restrict`
combines these facts with the grade embedding from step 3. For a subgroup
vector `X`, the vector `Ad(n₁⁻¹)(da(X))` belongs to `f.lattice v d` exactly
when `X` belongs to `b.lattice w d`, and its leading term is obtained by
applying `τ` to that of `X`. The same reasoning applies to `n₂` and `a'`
in the second field. The fixer field follows from `Compact.Full`,
`Chart.CarriesTo.fixes_iff` and `facetExtensionStatement` for the inclusions
`H ⊆ C'` and `H' ⊆ E'` (`fixer_iff`).

### Equality of double cosets

For related pairs `(p, q)` at `w₁` and `(p', q')` at `w₂`, the double cosets of
`p` and `p'` agree exactly when a rational point of `H` carries `w₂` to `w₁` in
`C'` (`piece_eq_iff_carries`), exactly when it does so in `H`
(`facetExtensionStatement`).

Both positions remain admissible at depth `d` for the subgroup transport `u`.
Restriction gives the position equations, and the two denominator conditions
are unchanged. Thus `motion_of_across` can apply `FacetAcrossStatement` to the
subgroup charts with identity inclusions and identity changes of apartment.
For these changes `Chart.carriesTo_of_eq_one` identifies a move between charts
with a move in a single chart. Applying the comparison in both orders shows
that a rational move exists in `H` exactly when one exists in `H'`. Reversing
the first two steps in the second field gives equality of the double cosets
of `q` and `q'`.

## Inputs

The hypotheses are `FacetPositionDescentStatement` for each field
and `FacetAcrossStatement` for both orders of the fields.
The Waldspurger bound makes the Weyl group order a unit in the residue field
(`weylUnit`). With this unit, `leadingAbsolute_of_normalized` extends the
absolute support theorem `leadingAbsolute` from charts built from words to
charts inheriting word vectors from an ambient chart.
