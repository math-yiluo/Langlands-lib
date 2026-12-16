# The character in normalized induction

`IsInducingCharacter` describes the unitary character of the adelic Levi
acting on an inducing form after the half modulus is factored out. It
requires continuity and triviality on both the canonical split component
and the rational points.

`LeviEigenform.inducingCharacter` obtains this description from the
norm-one eigenform equation, split equivariance and invariance under the
parabolic quotient subgroup. For a nonzero form, compose its eigencharacter
with the canonical projection to the norm-one subgroup. The projection
kills the split component by the product decomposition of the Levi. In
that decomposition the half modulus sees only the split component, so
split equivariance and the eigenform equation give the transformation
law on the entire Levi. A rational point lies in the norm-one subgroup
and fixes the form. Evaluation at a point of nonvanishing then gives
triviality of the character there. The zero form uses the trivial character.

`IsInducingCharacter.twist` multiplies the transformation law by the
parameter character using the Iwasawa height formula. In
`IsInducingCharacter.twist_unipotent_mul`, invariance of the twisted form
under the unipotent image allows a unipotent factor on the left. These
are direct consequences of the adelic normalization of the inducing space.
