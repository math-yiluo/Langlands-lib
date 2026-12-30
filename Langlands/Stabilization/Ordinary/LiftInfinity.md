# A single test at all infinite places

`joint_test` checks the four conditions of `InfiniteData.componentTests`
from `Endoscopy.Global.JointTests`. Fix the finite entries of a point $x$.
For a tuple $a$ of archimedean entries, evaluate the height extension at
`fill ha j x a`, which replaces all infinite entries together.

* The insertion of the archimedean group with identity finite entries is a
  continuous homomorphism. Multiplying by a fixed point supplies the chosen
  finite entries. A joint plot therefore gives a regular family by
  `LiftPlots`. The height cutoff is smooth on this family, and so is the
  original function after retraction by `smooth_pull`. Their product gives
  smoothness of the slice.
* The product of the prescribed compact levels has compact image under
  insertion. `Split.compact_le` places this image in the height domain, and
  its finite entries are trivial. Compatibility puts the given geometric
  compact subgroup inside this image. Maximality of the geometric subgroup
  gives the reverse inclusion. By `ArchCompact.finiteType_iff`, the two-sided
  translates on the domain span a finite-dimensional space. Extension and
  slicing are linear, and extension intertwines those translates. The image
  of that space thus contains all two-sided level translates of the slice.
* Insert an archimedean central element with identity finite entries. The
  transformation rule on the full product gives the inverse character
  multiplier at infinity by `LocalLabels.prod_places`.
* Project a compact set of representatives on the full product to its
  infinite coordinates. Projecting the central translating element gives
  the required representative for each nonzero value of the slice.

The resulting function is a joint test even when its archimedean variables
are coupled by the height extension.
