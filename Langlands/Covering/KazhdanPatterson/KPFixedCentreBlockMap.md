# Three blocks of restricted product coordinates

`kpBlockMap` puts a tuple of full local groups indexed by an embedding $v$ of a finite type, a second finite block $S$ of full local groups, and a tuple of level subgroups on the complement into the restricted product. This is the coordinate decomposition used to separate finite test places, the archimedean places and the compact level in the summand trace calculation. The construction works without compactness.

When $v$ misses $S$, the three evaluation formulas recover the inputs. The map is a continuous injective homomorphism. Continuity follows by factoring through the principal filter on the complement of the two finite blocks. The inverse on the box defined by the level conditions is continuous by coordinate evaluation. This gives `kpBlockMap.chart`. If the level subgroups on the complement are open, `RestrictedProduct.isOpen_coordinateBox` gives openness of the box and hence `kpBlockMap.isOpenMap`.
