# Detecting rational homomorphisms on the isocrystal

`VirtualCrystalInjectionStatement` concerns two abelian schemes over a perfect
field of characteristic p and a supplied `DieudonneRealization`. An additive
map from their rational Hom space extended to the p-adics to the reversed Hom
space of the rational Dieudonné modules is injective if it agrees on scaled
integral maps with restriction to the tower followed by Dieudonné realization.
The scalar embedding is `DieudonneModule.padicToWittFraction`.

This is the rational consequence of the tower comparison needed to bound
the multiplicity of the virtual reference. It isolates the use of the Hom
equivalence in `Langlands.Geometry.FormalGroup.DieudonneStatement`. It does
not construct that equivalence or assert fullness for abelian morphisms.
