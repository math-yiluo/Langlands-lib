# Orbital measures for regular Harris triples

The regular point count uses a finite centralizer covolume and two quotient orbital integrals for each triple. This is the measure data of Kottwitz’s formula (5.1)–(5.2) in *On the λ-adic representations associated to some simple Shimura varieties*, Inventiones Mathematicae 108 (1992), pp. 661–663.

`exists_regularTripleOrbitalData` pushes the chosen finite Haar factors to the ordinary centralizer away from \(p\) and to the twisted centralizer at \(p\). Commutativity of the regular rational centralizer makes these factor measures right invariant. The quotient measure existence theorem supplies compatible orbital measures. Mapping back along the inverse identifications recovers the original factors. Compactness of the real slice gives the counting-normalized finite quotient of finite mass.

`exists_regularTripleOrbitalFamily` uses geometric conjugacy to the rational stable-class representatives to transport the finite Haar factors. The resulting equalities identify the triple measures with the stable-class measures used on the geometric side. The construction assumes the geometric away centralizer equivalences, elliptic real-slice compactness, and right invariance of the ambient measures.
