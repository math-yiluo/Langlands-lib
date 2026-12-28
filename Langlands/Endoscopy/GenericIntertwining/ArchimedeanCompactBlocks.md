# Tempered blocks from relatively compact Weil image

`ComplexBlocks.ofCompact` and `RealBlocks.ofCompact` equip the list of
**any** presentation of a continuous finite-dimensional Weil representation
with the exponent condition of `ArchimedeanGrades`, assuming the image has
compact closure in the endomorphism space. The constructions keep the list
in its given order. No choice of invariant inner product is needed.

The argument uses `bounded_of_hasRelativelyCompactImage` from
`ArchimedeanPresentationExistence`. Transport the bound for a vector and a
linear functional across the presentation intertwiner. In a binary direct
sum, insert a vector in either summand and compose its linear functional with
the corresponding projection. This gives bounded matrix coefficients for
each summand. Recursion on the block list then reaches individual characters
or induced planes.

For a complex character $χ$, the coefficient of the vector $1$ for the
identity functional is $χ$ itself. If its norm ever exceeded one, evaluating
on positive powers of that element would contradict boundedness. Applying
the resulting upper bound to inverses gives $|χ(z)|=1$. At $z=2$ the
angular part is trivial, leaving $2^{2\operatorname{Re}(s)}=1$. Injectivity
of real powers with base two gives $\operatorname{Re}(s)=0$.

For a real character block, restrict to the complex Weil subgroup and use
`RealCharacterData.complexRestriction`, which has the original exponent.
For an induced plane, take the first coefficient of the first basis vector
on that subgroup. `realInducedRepresentation_ofComplex` identifies it with
the inducing complex character. Both cases therefore use the same bound and
the same exponent calculation.
