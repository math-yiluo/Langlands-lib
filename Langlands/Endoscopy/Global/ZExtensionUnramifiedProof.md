# Unramifiedness in central extensions by tori

`zExtensionUnramified` specializes a local result to the base change of a
given z-extension to $F_v$. It uses the same valuation and local field
instances as `IsUnramifiedGroup v`. Base change preserves the central closed
inclusion, fppf exactness with the specified kernel and connected reductivity.
Inducedness of the original kernel supplies the torus hypothesis.

## The field argument

Consider a central fppf quotient $p:H\to G$ of connected reductive groups
with closed torus kernel $Z$. The theorem
`hasSplitMaximalTorus_iff_of_centralTorusKernel` works over any field.

* If $H$ has a split maximal torus, `IsSplitTorus.fppfImage` constructs its
  closed split image in $G$. The fppf projection onto this image lets
  `IsMaximalTorus.image_of_centralFppfHom` prove maximality among all tori.
  The central kernel splits by
  `IsTorus.isSplitTorus_of_central_closed_in_split_reductive`, since it is a
  closed subtorus of the given split maximal torus.
* Conversely take a split maximal torus $T$ of $G$ and suppose $Z$ splits.
  Form $P=H\times_G T$. `SubgroupPreimage` identifies the kernel of
  $P\to T$ with $Z$ and supplies the closed central inclusion and fppf
  quotient. The preimage is affine as a closed subgroup of $H$. Thus
  `CentralExtensionHopfSpec.isSplitTorus_of_split` shows that $P$ splits.
  Applying `SubgroupPreimage.isFibrewiseMaximalTorus_of_isRelativeTorus`
  gives maximality on the residue fibres. Take the field point from the
  ground field to itself and reflect maximality along that field extension.

## Passage to a local field

`groupUnramified_iff_of_centralTorusKernel` uses the Borel equivalence
`isQuasiSplit_iff_of_centralFppfQuotient` over the local field itself. It
uses the field argument above after base change to the inertia fixed field.
Finally `groupUnramified_iff_of_isTorus` converts splitting of the kernel
over that field to the full unramified condition on $Z$.
