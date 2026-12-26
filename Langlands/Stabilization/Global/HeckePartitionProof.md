# Partition of the ordinary isotypic parts

`heckePartition` proves `HeckePartitionStatement` (module
`Langlands.Stabilization.Global.HeckePartition`) for the canonical right action
on the automorphic $L^2$ space. It uses the three hypotheses of the statement:
the common adelic twist and spectral norms at all levels (`CommonNorms`), the
existence of an infinitesimal character and an outside Hecke character on each
irreducible subrepresentation with a nonzero outside fixed vector
(`Characters`), and the inclusion of every occurring pair in the given set of
pairs (`Full`). No injectivity condition on the map $q$ out of the global class
set is used. The proof first establishes `Selections` (`HeckeDiscrete.selections`)
and then derives `Partition q` from it for every $q$
(`HeckeDiscrete.partition_of_selections`).

## Detection and uniqueness at one level

`HeckeDiscrete.eventually_visible` (module `HeckeVisibility`) gives a nonzero
outside fixed vector of each isotypic part at all sufficiently large sets of
excluded places; together with `eventually_ge_atTop` this yields a visible level
containing the initial set $V$.

At any level where the part $E$ has such a vector $y$, the general Hilbert-space
lemma `exists_fixed_representative` finds an irreducible subrepresentation $W$
of the type of $E$ on which the orthogonal projection of $y$ is nonzero. Indeed,
if $y$ were orthogonal to every irreducible equivalent to a representative, it
would be orthogonal to the closure of their span, which is $E$ and contains $y$.
The projection onto $W$ commutes with the unitary action, so it maps fixed
vectors to fixed vectors.

On $W$ the hypothesis `Characters` gives an infinitesimal character $\nu$ and an
outside Hecke character $\chi$ selecting $W$, so
`mem_levelSelectedParts_iff_fixed` places $E$ among the parts selected by
$(\nu,\chi)$, and `Full` puts this pair in the given set. Conversely
(`visible_of_mem`) a part selected by a pair contains the nonzero fixed vector
of the selected irreducible, so it is visible.

For uniqueness (`pair_eq_of_common_part`), `Label.eq_of_common_part` shows that
two labels selecting the same part have equal infinitesimal characters and equal
values on the away group. Its compactness hypothesis comes from the realization
of the outside subgroup by the level `J.K`, and `AdelicLevels.eventually_mem`
gives the cofinite local membership it needs. The values `awayHeckeValue` vanish
off the away group, so they agree everywhere, and `awayHeckeValue_injective`
identifies the two Hecke characters. This proves `visible_iff_unique_pair`, the
second field of `Selections`.

## Comparing levels

Let $S\subseteq T$ (`nested_labels`, `compatible_pairs`). By `CommonNorms` the
twist and norm data at the two levels coincide, so both labels live in the same
archimedean model. Both select the defining irreducible representative $W$ of
the part (`isotypicPart_mem_selectedParts_iff`). Take the nonzero smooth vector
$y\in W$ fixed by the outside subgroup at $S$ that the first selection provides.
Applying the two central actions to $y$ and cancelling $y$ equates the
infinitesimal characters, hence the radii. The vector $y$ is also fixed by the
smaller outside subgroup at $T$ (`outside_antitone`). At each finite place
$p\notin T$ and each $g$ in the local group, take a finite transversal of the
double coset $K_p g K_p$ (`exists_isDoubleCosetTransversal`). By
`HeckeSpectrum.transversal_ofPlace` its image under the inclusion at $p$ is a
transversal for the outside double coset at both levels, so both eigenvalue
equations apply to $y$ with the same finite sum, and cancelling $y$ equates the
two spherical values at the element inserted at $p$. The `satake` fields of the
two joint data express the local evaluations of the two families at $p$
through these spherical values. Since the bad set of places is contained in
$V\subseteq T$, the local evaluation at $p$ is injective (the field `separates`
of `HeckeSpectrum`), so the two families have the same value at every place
outside $T$, which is the restriction law. This proves the third field of
`Selections`.

For two arbitrary levels at which a part is selected (`radius_class_eq`), the
part is visible at their union by `visible_mono`. Comparing each of the two
labels with the unique label at the union shows that they have the same radius,
and, since restriction does not change the class modulo agreement at almost all
places (`class_restrict`), the same global class, before $q$ is applied.

## Fibres

For a part selected by a pair $a$ at some level,
`mem_parts_iff_of_selected` shows that membership of the part in `D.parts q t c`
is equivalent to membership of $a$ in the joint fibre over $(t,c)$ at that same
level. At a fixed level, the uniqueness of the selecting pair gives the
disjointness of the selected sets for distinct pairs of the fibre, and the
visibility criterion together with this membership test gives the coverage
part of `Covers` (`covers_of_selections`). Visibility at some level gives
exhaustion, and the same membership test shows that a part lying in the sets for
$(t,c)$ and $(t',c')$ forces $(t,c)=(t',c')$. Finally, the norm specification
`AdelicSpectralNorms.spec` supplies a Harish-Chandra parameter whose imaginary
coordinates compute the radius as a square root (`parameterSize`), so every
radius is nonnegative and every nonempty set `D.parts q t c` has $t\ge0$.
