# Proof of finite product parametrization

The common construction `product_of_local_detection` retains a fixed reference
point outside $R$. Take $R$ large enough for integral uniqueness and the
coset condition at every omitted finite place. For each tuple of indices
use `SimilitudeTensorLevel.exists_of_eventually_level` to glue the listed
points and the unchanged components. The fibre conditions hold locally and
imply norm one. Local detection of adelic conjugacy and distinctness in each
list imply that different tuples give different classes.

To cover a point of the fibre integral outside $R$, choose a matching index
at each place in $R$. At every omitted finite place use the uniqueness
assertion of `similitudeFibreLevelUniqueness`. At infinity the ordinary
class is unique by `similitudeInfiniteConjugacy`. For the twisted fibre
that same result conjugates the diagonal image of the parameter to each
ordered norm. In the cyclic real chart the initial coordinate of each
such conjugation identifies the corresponding ordered product with a
conjugate of the parameter. Conjugate products give twisted conjugate
points by `cyclicProductAmbientChart_twistedConj`, prescribing the first
coordinate of the conjugator and all but the last component of the result.
Projecting to each real place completes local comparison. Now
`similitudeFibreOrbitLocalGlobal` gives adelic conjugacy. The same result
supplies the closed orbits used in `similitudeLevelCosets` for the asserted
coset condition.
