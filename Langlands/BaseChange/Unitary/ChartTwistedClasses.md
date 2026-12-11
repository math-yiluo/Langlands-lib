# Twisted classes inside a subgroup cut out by a multiplier

The module `Langlands.BaseChange.Unitary.ChartTwistedClasses` is group theory for chart
subgroups. Let `ν : G →* A` be a homomorphism to a commutative group, `C ≤ A` a subgroup,
`J = ν⁻¹(C)` (`C.comap ν`), and `τ : G →* G` a twist. Twisted conjugation is
`twistedConj τ g x = g⁻¹ · x · τ(g)`. `IsTwistedConjugate H τ δ δ'` means
`δ' = h⁻¹ · δ · τ(h)` for some `h ∈ H`. `ConjugacyRepresentatives τ X`
(`KottwitzStableOrbitalMatching`) is a finite family of points of `X` that meets every
twisted class (under the whole group) of a point of `X`, with no two members in one
class.

The module shows that the twisted `J`-classes inside one twisted `G`-class are indexed by
multipliers, in the form `ChartClassIndexing` of `SimilitudeChartGroup`. It also shows that
the resulting families of class representatives are finite. This is the multiplier
bookkeeping for passing between a similitude group and its subgroup of points with a
constrained multiplier. The results are derived from the definitions by direct group
computations.

## Indexing

- `map_twistedConj`: `ν(g⁻¹ x τ(g)) = ν(x) · ν(τ g) / ν(g)`.
- `isTwistedConjugate_comap_iff`: for `x, g, h : G`, the twisted conjugates
  `twistedConj τ g x` and `twistedConj τ h x` are twisted conjugate under `J` if and only
  if `ν h / ν g` lies in `ν(T) ⊔ (ν(G) ⊓ C)`, where `T = twistedCentralizer τ x`.
- `chartClassIndexing_of_finite`: `ChartClassIndexing ν C B' τ x` holds for `x ∈ J`
  under four conditions: `B' ≤ ν(G)`, `ν(T) ⊔ (ν(G) ⊓ C) ≤ B'`, finiteness of the
  quotient of `B'` by this subgroup, and the criterion that `twistedConj τ g x ∈ J` exactly
  when `ν g ∈ B'`.
- `twistedConj_id_mem_comap`: ordinary conjugates of a point of `J` stay in `J`.
- `twistedConj_mem_comap_iff`: if `ν ∘ τ = s ∘ ν` for an endomorphism `s` of `A`, then
  `twistedConj τ g x ∈ J` if and only if `ν g` lies in `ν(G)` and `s(ν g) / ν g` lies in
  `ν(G) ⊓ C`.

## Subgroups

For a subgroup `J ≤ G` and a twist `τJ` of `J` that restricts `τ`:

- `isTwistedConjugate_top_subgroup_iff`: twisted conjugacy of points of `J` under all of `J`
  for `τJ` is twisted conjugacy under `J` for `τ`.
- `twistedCentralizer_subgroup`: the twisted centralizer in `J` of a point of `J` is the
  preimage of its twisted centralizer in `G`.

## Finite families of representatives

- `twistedConjugacySetoid τ`: twisted conjugacy under the whole group, as an equivalence
  relation.
- `nonempty_conjugacyRepresentatives_of_finite`: a finite subset `S ⊆ X` that meets the
  twisted class of every point of `X` gives a family of class representatives of `X`.
- `nonempty_conjugacyRepresentatives_pi`: families of representatives in finitely many
  factors give one for the product set, with the coordinatewise twist.
- `exists_finite_chartClasses`: suppose `ChartClassIndexing ν C B' τ x₀` holds and `X`
  contains every chart point that is a twisted conjugate of `x₀` under `G`. Then some
  finite subset of `X` meets the `J`-class of every such point. One takes a twisted
  conjugate for each element of the finite multiplier quotient, using a preimage of each
  coset.
- `nonempty_conjugacyRepresentatives_comap`: suppose the ambient set `Y` has finitely many
  twisted `G`-classes, `X ⊆ J` lies in `Y` and is closed under twisted conjugates that stay
  in `J`, and every point of `X` satisfies the indexing. Then `X` has a finite family of
  twisted `J`-class representatives. The proof combines `exists_finite_chartClasses` over
  the finitely many ambient classes.
