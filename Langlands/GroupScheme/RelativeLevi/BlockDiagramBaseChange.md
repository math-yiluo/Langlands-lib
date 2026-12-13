# Pullback and transport of block diagrams

`BlockPointModel.baseChange` reads matrix entries and multipliers via `baseChangePointsEquiv` on the same test scheme viewed over the original base. The point equivalence preserves multiplication, is natural on tests, and is bijective, so it transfers the support and lifting conditions. `Diagram.baseChange` uses `SubgroupFunctor.range_baseChangeHom` for the two image tests. For the unitriangular test it uses `mem_range_kernelι_iff` and preservation and reflection of the identity by the point equivalence.

`BlockPointModel.transport` instead reads coordinates through a group isomorphism. The three squares of `Diagram.transport` give the image and kernel tests via `IsPointProduct.mem_range` and `IsPointProduct.mem_kernel` applied to singleton projections.

`Diagram.pullbackSquare` starts with a diagram after one base change and realizes its further pullback through the other route around a commuting square. The isomorphism `squareIso` uses functoriality of pullback composition, so its naturality supplies all three squares of homomorphisms.
