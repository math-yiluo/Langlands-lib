# Morphisms of cocenter pairs

For reductive pairs with cocenters `C` and `D`, `Cocenter.exists_maps`
constructs a morphism of the associated torus pairs from a morphism of the
original pairs. It also gives the commuting squares with the two projection
maps. This is the functorial version of the descent used to construct the
quotient map of `ReductiveObject.Cocenter`.

A homomorphism carries derived group into derived group. Composing it with
the target cocenter projection therefore kills the scheme kernel of the
source projection. Apply `FppfHomDescent.existsUnique_hom` twice, before and
after dividing by the distinguished finite central subgroup. Precomposition
with the source cocenter projection detects equality by the epimorphism
property of the underlying fppf map, so the two descended maps commute with
the quotient maps. Compatibility on the distinguished subgroups follows
from the first projection square.

`torus_read_natural` rewrites naturality of a Kaletha torus family in the
inverse direction with values in the reductive augmentation quotient.
A cocharacter representing a torsion class maps to one representing a
torsion class, since the square carries augmentation generators to
augmentation generators. Apply torus naturality to those representatives
and use `latticeEquiv_val` and `fromTorusLattice_torus` to compute their
images. The square and identity lemmas for `schemeMap` and `mapPlus` use
representatives and functoriality on points and on fundamental groups.
