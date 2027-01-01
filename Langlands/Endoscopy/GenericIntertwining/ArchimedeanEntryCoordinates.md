# Coordinates on the whole split dual of a complete linear flag

Let $d=\dim_{\mathbb R} K$. In the standard matrix model with star
involution, `entryVector i` is $E_{ii}/d$ in the split part, and
`entryCoordinates z i` is the value of the split parameter $z$ on this
vector. `entryEquivalence` gives mutually inverse maps between the tuples
of complex exponents and the complex dual of the split part. It includes
the central coordinate and is stated as a bijection of types.

The complete flag is minimal. Each real diagonal matrix unit is
self-adjoint, belongs to the Lie algebra and commutes with the split
part, so minimality places it in the split part. Direct evaluation of
`entryParameter` gives the left inverse. To prove the right inverse,
`sum_entryVector` expands a split element $X$ using coefficients
$d\operatorname{Re}(X_{ii})$. The diagonal entries are real and all
off-diagonal entries vanish. Real linearity of the parameter then gives
the reconstruction formula.

`entryCoordinates_axis` applies `entryParameter_axis` to that reconstruction.
It computes the argument of a detected factor as the ordered difference of
two coordinates at every split parameter, assuming the signed permutation
lifts transport the Levi. This is an internal extension of the normalized
absolute-value calculation in `ArchimedeanEntryAxis` to the whole parameter
space, for the inversion factors in AGIKMS v3 §1.7 pp. 24–25 and Lemma
2.2.1 p. 39.
