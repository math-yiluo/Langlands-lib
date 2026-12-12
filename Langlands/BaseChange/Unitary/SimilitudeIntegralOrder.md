# The matrix order as a similitude algebra

Let `C` be a similitude model with multiplier ring `S`. Let `O` be the
subring of those elements of `S` whose nonnegative powers lie in a compact
set. The continuous scalar map carries each such element to a tuple with
compact powers. In every coefficient field this is the condition of belonging
to the ring of integers. Consequently the scalar matrices of `O` lie in
`C.unitary.order`.

`SimilitudeModel.integralMatrixAlgebra` uses these scalar matrices to make
the matrix order an `O`-algebra. `SimilitudeModel.integralAdjoint` restricts
the adjoint to that algebra, using `UnramifiedUnitaryDatum.involution_mem_order`.
`SimilitudeModel.integralInclusion` takes the matrix unit and multiplier unit
to their images in the ambient rings and preserves the similitude equation.

These constructions specialize the congruence of the similitude equation with
inclusions of rings to the integral matrix coordinates. The relation of
reductive integer models to hyperspecial subgroups is discussed in J. Tits,
*Reductive groups over local fields*, §1.10, pp. 36–37, and §3.8.1, p. 55.
