# Finite-place factors of the Gram normalization

For \(d\in\mathbb Q^\times\), the local factors \(|d|_v^{1/2}\) are one at
all but finitely many finite places. Their product is \(|d|^{-1/2}\), by the
rational case of the number-field product formula in Mathlib and
multiplicativity of the nonnegative square root.

For a nondegenerate rational pairing, apply this identity to its Gram
determinant in an integral lattice basis. The square of the product of the
finite-place factors is the inverse of the absolute Gram determinant, the
same expression used in `FiniteAdelicLatticeHaar` for the squared additive
volume of the completed lattice.
