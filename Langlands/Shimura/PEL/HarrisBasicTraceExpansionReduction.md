# Reduction of the Harris basic trace expansion

`HarrisBasicTraceExpansionDataStatement` formulates coefficient-independent inputs for
non-tempered representations. The inputs are an integral expansion of the integrated operator
trace on left-\(K_\infty\)-finite Harris tests, agreement of scalar actions of the enveloping
centre for the isolated tempered terms, and a nonconstant polynomial describing one central
element on the imaginary members of each basic family. The polynomial is evaluated in a
single real parameter coordinate, required to distinguish the imaginary parameters of that
family.

The integral expansion and control of the central actions are motivated by Clozel–Delorme's
form of the Harish-Chandra–Zuckerman theorem. In their parametrization the infinitesimal
character of a basic induced representation is the Weyl orbit of the inducing infinitesimal
character plus the induction parameter. In a one-dimensional affine family of such
parameters, restriction of a Weyl-invariant polynomial to the line gives a polynomial in
the parameter. The reduction takes a nonconstant polynomial of this kind as input, along
with the basic families as defined in `HarrisIntegralTraceExtensionInputs`.
[Clozel–Delorme (1990), §2.1, §5.2 and Théorème 1](https://numdam.org/articles/10.24033/asens.1602/).

`harrisBasicTraceExpansionReduction` reuses the scalar witnesses for the dual infinitesimal
character to transfer the predicate between an isolated term and the original representation.
For a basic family with a matching constituent, the action of the selected central element
on the nonzero dual coefficient space fixes a single scalar. The matching parameters inject
into the roots of the nonconstant polynomial minus that scalar. The trace-class theorem for
left-finite Harris tests and the characterization of `HasTrace` by the integrated operator
then give the directed trace equality. In the tempered case the original representation is
the sole isolated term and the family sum is empty.
