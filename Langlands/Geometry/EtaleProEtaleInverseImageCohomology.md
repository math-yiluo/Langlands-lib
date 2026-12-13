# Inverse image in the étale to pro-étale cohomology comparison

The comparison `extToProEtaleH` interprets cohomology of an étale module sheaf as Ext from the regular coefficient sheaf and sends it to abelian pro-étale cohomology. The change of sites is the morphism from the pro-étale topos to the étale topos in Bhatt and Scholze, *The pro-étale topology for schemes*, §5.

For a scheme morphism, `proEtaleFunctorUpperStar` moves inverse image through the change of sites, then through the forgetful functor and the universe lift. The proof of `proEtaleUnit_upperStar` follows the class of \(1\) through those comparisons. It uses the pullback isomorphism for the constant integer sheaf and `etaleUnit_pullback` for the regular coefficient sheaf. The theorem `extToProEtaleH_inverseImage` then follows from composition of the exact-functor Ext maps and their naturality in the comparison between functors.
