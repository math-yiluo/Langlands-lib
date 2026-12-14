# A scalar normalizing the polarization

For the embedding $i$ into the Witt fraction field and a multiplier $m$ with the valuation of $p$, `PeriodicEmbedding.exists_normalizer` constructs one nonzero scalar $d$ satisfying
$$
\sigma(d)i(m)=p d.
$$
The valuation condition is taken at the given embedding in the algebraic closure of the $p$-adics. The spectral norm criterion for integrality gives monic equations for $m/p$ and its inverse over the base integers. Transporting those equations along the map to Witt vectors and using integral closedness shows that $i(m/p)$ comes from a Witt unit. Mathlib's Witt vector Frobenius rotation for this unit and $1$ then gives the equation. This scalar depends on the multiplier and the embeddings and works independently of the vectors in a virtual frame.
