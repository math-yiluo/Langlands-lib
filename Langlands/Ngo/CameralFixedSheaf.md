# The sheaf of twisted fixed families

Let $B$ be the underlying scheme of the base of a toral twist over $S$.
For an auxiliary torsor with change of group $\delta$,
`Langlands.Ngo.Cameral.FixedSheaf.functor` is a presheaf of types on
schemes over $B$. The equivalence `equiv` identifies its value at the
underlying map of a parameter $c$ with `families A δ c`. The formula
`equiv_map` identifies its maps with `familyRes`. The natural transformation
`change` uses the map `reframe` in these coordinates on the slice over $B$.

This construction is internal to the descent proof for the twisted fixed
group. It expresses the family description in a category where one can
apply representability descent. It makes no assumption on the size of the
discrete group relative to the universe of the field.

* The initial presheaf `points` indexes its coordinates by arrows in the
  slice over $B$. A coordinate is a multiplicative homomorphism from the
  character lattice to units on the test. Restriction of frames uses the
  forgetful functor from schemes over $B$ to schemes over $S$. `read` and
  `build` compare this indexing with the indexing by maps over $S$ into a
  test with parameter $c$. Naturality applied to the identity of the
  underlying scheme proves the two inverse identities.
* `points_isSheaf` works for every subcanonical topology on this slice.
  For each frame over a test arrow, pull the covering sieve back along the
  arrow. The given local families evaluated at restrictions of the frame
  form a compatible family of torus values. The diagonalizable group
  represents these values by `RelativeMultiplicativeType.pointsEquiv`, so
  they glue uniquely. Separatedness proves both naturality and the
  semidirect product transformation law for the glued coordinates, then
  gives uniqueness of the global family. No torsor section is glued here.
* To shrink the types of values, for each test admitting a torsor section
  choose one such section. Record only the values for lifts in restrictions
  of this section along further maps. These records use only indices small
  in the universe of schemes. `FamilyChart.existsUnique` recovers the
  restricted family at each such test. Every frame occurs over a test
  admitting a section, so the record is injective. `isSheaf` transports the
  sheaf property to the resulting smaller functor for the fppf topology.
