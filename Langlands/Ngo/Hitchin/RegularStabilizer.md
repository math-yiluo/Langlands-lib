# The regular stabilizer after twisting by a line bundle

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2.3, formula
(2.2.4), p. 31, describes a gerbe banded by the regular centralizer over
the quotient of the characteristic base by dilation. The following is the
stabilizer calculation for this assertion, in the more general setting of a
scheme action with a characteristic map and a comparison homomorphism.

For `A : StabilizerEvaluation b χ J`, `A.IsRegularOn U` says that for every
scheme over the base, a field `x` landing in `U`, and a parameter `c = χ(x)`,
each group element fixing `x` is the evaluation of a unique point of `J` over
`c`. This uses all test schemes. In particular `IsRegularOn.injective` gives
injectivity at every such field. The group law, naturality and conjugation
laws are part of the evaluation.

`RegularStabilizerStatement` has two parts.

* For a comparison from the section group to the universal stabilizer that
  is equivariant and becomes an isomorphism on `U`, its evaluation is regular
  on `U`.
* Given regular evaluation on a dilation-stable open, compatible dilations on
  the field, parameter and group, and line twists representing all three,
  the induced evaluation is regular on `LineTwist.twistOpen` for the same
  line bundle. The field dilation commutes with the ambient action and the
  characteristic map intertwines the field and parameter dilations.

The second part applies even without a chosen section after twisting. It
identifies the stabilizer on the twisted regular locus and makes no claim
of a global neutralization there.
