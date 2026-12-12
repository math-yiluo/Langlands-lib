# The finite special unitary order

Evaluating a unitary matrix on an ordered orthonormal basis gives an
ordered orthonormal family of full length. Such a family is linearly
independent and determines a unique isometry taking the basis to that
family. `unitaryEquivOrthonormalFamilies` builds this equivalence for
the subgroup preserving the actual Hermitian form.

The determinant maps the unitary group in positive dimension onto the
norm-one units, whose order is \(q+1\) for base field size \(q\). Its
kernel is the special unitary group. `card_specialUnitarySubgroup`
uses the finite group cardinality formula for that map. The factor
\(q+1\) cancels the one-dimensional norm-one vector count in the
orthonormal basis product. This yields the special unitary order
underlying [Wall's finite unitary order formula, equation (2.6.1)](https://doi.org/10.1017/S1446788700027622).
