# Comparing the dimensions of the fibers

`virtualEndEmbedding` proves `VirtualEndEmbeddingStatement`. Every module over the semisimple ring $B$ is projective, so extension to a field $W$ over $B$ preserves the given injection. Use `virtualProjectiveEnd` on each side to identify the resulting spaces with endomorphisms of the extended modules. The dimensions are the squares of the respective module dimensions. Their inequality yields a linear injection of $W\otimes_B U$ into $W\otimes_B V$.

Apply this construction to the residue fields at the finitely many maximal ideals. The isomorphism `IsArtinianRing.equivPi` expresses the ring as their product. Tensoring this isomorphism with each module and distributing over the finite product identifies the module with the product of its fibers. Transport the product of the fiber injections along these identifications.
