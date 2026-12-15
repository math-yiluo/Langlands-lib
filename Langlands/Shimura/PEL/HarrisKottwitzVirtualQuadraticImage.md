# Images of eigenspaces in a residue quotient

`QuadraticOperator f a b` asks that the difference of the two roots be a unit and that the monic quadratic with those roots annihilate the operator. The two eigenspaces then split the module over the original ring. Indeed, the difference of the operators obtained by subtracting the two roots is invertible, and each of these operators maps into the kernel of the other.

`DualReduction ρ f q T` records surjections from the ring to a field and from the module to a vector space over that field, with compatible scalar actions. The action of `T` on linear forms is given on the quotient by precomposition with `f`. The subspace `DualReduction.imageSpace` is the image under `q` of an integral eigenspace. The two images still span, and the action on linear forms separates them since the reduced roots are distinct.

`DualReduction.image_finrank` assumes a finite-dimensional quotient and a characteristic polynomial for `T` with the two reduced roots of exponents `m` and `n`. The first image has dimension `m`. The annihilator of the second image lies in the first dual eigenspace, so the first image has dimension at most the first root multiplicity. The symmetric bound and the total degree give equality.

This is an elementary linear algebra lemma for computing a Frobenius cokernel from a dual tangent action in the regular virtual comparison. It uses Mathlib's bounds on geometric multiplicity and its dimension formulas for annihilators.
