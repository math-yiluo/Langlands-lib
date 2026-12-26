# From a derived action to the cap operators on stalks

Let \(c:H\otimes^{\mathbf L} A\to A\) be a morphism of bounded
constructible complexes on a scheme with Noetherian underlying space.
For the degree minus one action used in Ngô §§7.4.6–7.4.9 and
Proposition 7.7.4, the input here is the derived morphism itself.
No algebra law on `H` is required.

`capCohomology` pairs the ordinary cohomology sheaves of `H` and `A`
in degrees `-1` and `m` by `CapDerived.product`, then applies ordinary
cohomology in degree `m - 1` to `c`. Its naturality follows from that
of the cross product. `derivedCap` applies `capSections.exists_total`
to these maps. At each point `x` it gives a linear map from the fibre
of \(H^{-1}(H)\) to endomorphisms of the direct sum of the ordinary
stalk cohomology of `A`.

`derivedCap.computes` specifies this map on homogeneous germs and
`derivedCap.germs` supplies the hypothesis for the residue equivariance
and diagonal arguments of `DiagonalGerms`. `derivedCap.specializes`
intertwines the operators across any transformation of the fibre functors
that transports germs along a map of site points.

For maps \(l:H\to H'\) and \(r:A\to A'\) intertwining the derived
actions, `derivedCap.naturality` proves that the total stalk map of `r`
intertwines the operators with acting vector transported by `l`. The
proof uses naturality of the pullback unit and geometric evaluation on
germs. Induction on the direct sum reduces the equality to the commuting
square of section pairings on common representatives.

Constructing the geometric action, identifying a Tate quotient, and
proving exterior algebra relations or freeness require further arguments.
