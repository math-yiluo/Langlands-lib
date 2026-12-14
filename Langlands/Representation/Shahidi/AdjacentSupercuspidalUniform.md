# Adjacent ranks with a smaller first block

`LeviUniformSupercuspidalAdjacent` asks for a single additive Haar measure for the intertwining integral for all generic supercuspidal pairs of ranks $m+1$ and $1+m+1$. The Jacquet integrals use the two rectangular products of the given self-dual measure.

`leviUniformSupercuspidalAdjacent` obtains this measure from the unitarizable comparison at conductor zero before choosing the representations. Each supercuspidal representation admits a real determinant twist making it unitarizable. These twists are smooth and preserve genericity and supercuspidality. The second central character acquires the restriction of its twist to scalar matrices. The determinant power on the scalar $-1$ is one because the valuation of $-1$ vanishes.

Apply the unitarizable comparison to the twisted pair. Translate the spectral parameter back for the first block using the strict rank inequality, then for the second using the unchanged central character value at $-1$. Both twist laws preserve all three measures. The inverse twists cancel, giving the comparison for the original pair.
