# Frobenius parity for a frame on the regular field

For a field family $b$, a basis $v$ and a frame $\xi$ taking values in the dual space, `CrystalPeriod.frameDet` is the determinant of the matrix with entries $\xi(1\otimes b_i)(v_j)$. The rational algebra structure used in the tensor product is explicit.

Let $b$ now be a basis over the quadratic subfield. Suppose the frame separates vectors, intertwines multiplication by field elements with their pullbacks on the CM fibre, and satisfies the Frobenius equation with returned factor $z$. Write $o$ for the order of the component norm of $z$, $H$ for the sum of the prescribed Hodge multiplicities over the section, and $s$ for the supplied pairing order. Assume $o=-H$ in the split case and $o+H+s$ even otherwise.

Under the residue embedding compatibility, `WittQuadratic.frame_parity` gives an integral basis whose scalar extension produces a nonzero evaluation determinant $e$ on the joint field basis. The real parity test is equivalent to splitting or evenness of $v(e)+s$.

The proof specializes the field action to the quadratic generator and identifies its pullback with the extended integral operator. The frame then defines a quadratic evaluation on the integral module. Its Frobenius identity follows by restriction, so `evaluation_parity` gives a basis. The equality of determinants follows entry by entry from the description of the joint field basis and the formula for a scalar-extended basis vector.
