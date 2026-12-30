# Testing the opposite singleton plane by its determinant

`criticalOdd` uses the single index to read the symplectic double pattern. At the given site the index is inactive, so every raw bit is zero. At a different site of equal character, `Data.distinguish` forces the opposite target. Now the block is active and has multiplicity two. The special determinant condition occurs precisely in the Arthur series with negative original target.

In that case the sum expressing the determinant reduces to one bit times the block dimension in `ZMod 2`. For odd dimension this forces the bit to vanish. In every unobstructed case the constant bit one satisfies the defining conditions of `raw`, since the dimension is even if the special condition applies.

`ofVanishing` applies the determinant kernel identity to every element of the matrix centralizer. The identity component thus fills the centralizer. Every element of the further quotient has a representative in the component kernel, so the quotient is a subsingleton.
