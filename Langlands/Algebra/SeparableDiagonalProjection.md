# The diagonal projector for two commuting field actions

Let $F/K$ be a finite extension in characteristic zero. The multiplication map $F\otimes_K F\to F$ singles out the diagonal factor. `diagonalProjector` is its idempotent. This is a linear algebra construction for isolating the part of a bimodule where the left and right actions of a commutative field agree.

The tensor product is semisimple by `Langlands.Algebra.isSemisimpleRing_tensor_of_finiteReduced`. Take an idempotent generating the kernel of multiplication and subtract it from one. The result is idempotent, maps to one and kills each $a\otimes 1 - 1\otimes a$.

For any representation by linear endomorphisms the last identity makes the two field actions agree on the image. Conversely, if they agree at a vector, tensor induction shows that every tensor acts there as its product in the second factor. The projector thus fixes the vector. This gives both `diagonalProjector_fixed_iff` and `diagonalProjector_mem_range_iff`.
