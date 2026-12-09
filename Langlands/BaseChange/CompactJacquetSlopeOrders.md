# The Jacquet slope chamber in determinant orders

`mem_compactJacquetSlopeChamber_iff_orders` rewrites the ordinary slope chamber as two conditions. Each block has a single slope and the centered determinant slopes strictly decrease in block order.

The proof uses `determinantOrder_of_mem_compactSlopeSet` with the block rank as exponent to identify the order of each rescaling witness with the determinant order of that block. The order reverses the normalized valuation on nonzero elements and takes powers to integer multiples. The comparisons of valuation powers in `compactJacquetSlopeChamber` therefore become comparisons of the orders divided by the positive block ranks. Subtracting the same mean from each of these quotients preserves the strict comparisons.
