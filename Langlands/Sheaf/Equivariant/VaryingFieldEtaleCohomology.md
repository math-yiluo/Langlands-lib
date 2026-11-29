# Étale cohomology with semilinear actions

Let `X` be an analytic space with a specified complete ultrametric field
and `ρ` a group action by actual automorphisms of that pair. The automorphisms
may move the field coefficients. The ordinary site in this construction is
`VaryingFieldEtaleSite X`, whose coverings are jointly surjective on the
analytic points. Its twisted site uses the arrows labelled by group elements.

`varyingFieldEtaleCohomologyRep` is the right derived functor of the
representation-valued global sections on the twisted site.
`varyingFieldEtaleCohomologyForgetIso` identifies its underlying module
functor with `varyingFieldEtaleRestrictionCohomology`, obtained by
restriction to untwisted arrows followed by right derived sections over
the identity of `X`. Thus this cohomology has the group action induced by
the sheaf equivariance. The comparison is natural in the module sheaf in
every degree.

The identity is an étale test because it is the image of the fixed-field
identity under the fibre inclusion. The proof of the comparison applies
`restrictionGlobalCohomologyIso`. The coefficient universe contains the
test objects and their hom types, and the group is small in that universe.
These size bounds give sheafification, enough injectives and the pointwise
right Kan extensions used in restriction. The module coproducts indexed by
the group are exact.

This construction concerns sheaves on the twisted site for the abstract
group. It supplies the action before imposing the open stabilizer
condition. Comparison with the small étale site over a fixed field and
the smoothness comparison require additional geometric arguments.

The varying-field analytic category and the semilinear action on completed
scalar extension occur in Berkovich, *Étale equivariant sheaves on p-adic
analytic spaces*, §1.1, printed and PDF pp. 1–2, especially Example 1.1.1(i).
The abstract equivariance and its section action are in §1.4, p. 7. The
action on the underlying cohomology is the input to the smooth comparison
and group cohomology in §1.6, Theorem 1.6.1(i)–(ii), p. 13. The restriction
comparison here uses the categorical right derived functors on the
varying-field twisted and ordinary sites.
