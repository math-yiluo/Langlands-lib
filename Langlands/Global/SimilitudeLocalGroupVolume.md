# Local congruence volumes in the regular trace normalization

`HasLocalCongruenceVolumeFactor` means that one positive scalar relates the masses of sufficiently deep congruence subgroups to those of their Lie lattices for every full rational order at the given finite place. The divisibility condition on the level may depend on the order.

`exists_localCongruenceVolume_level` proves this property for fixed group Haar and regular-trace additive Haar using `exists_localOrderExponentialVolume`. It reindexes an integral order basis by the dimension of the rational algebra. The completed order is its coordinate unit ball, so the exponential-volume theorem gives a radius for each order with the same Haar scalar. A sufficiently large power of the underlying prime has norm below the radius. All its positive integer multiples remain below the radius by the ultrametric bound on the norm of integers.
