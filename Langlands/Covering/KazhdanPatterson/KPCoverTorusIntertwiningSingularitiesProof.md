# Level-uniform continuation of torus intertwining operators

The theorem `kpCoverTorusIntertwiningSingularities` proves
`KPCoverTorusIntertwiningSingularitiesStatement` for the adelic
Kazhdan–Patterson cover in every positive degree. The Lean proof applies
`kpCoverTorusIntertwiningSingularitiesReduction` and uses
`WeilHilbertSymbol.kpStarSelectedEntireContinuation` for the entire
selected-place continuation. The two results use the same covolume-one
additive adelic Haar measure and faithful coefficient character.

The reduction chooses the closed root singular sets of empty interior before
the finite level and the compact-finite section. It transports the domain
defined by these sets from the standard Borel data to the given parabolic and
maximal compact.
