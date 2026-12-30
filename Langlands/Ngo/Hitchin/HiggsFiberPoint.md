# Computing the Hitchin fibre at the parameter scheme

For a parameter $a$ over $A$, `higgsFiberAtParameter` identifies the
original groupoid of pairs with characteristic $a$ with the value of
`higgsFiberStack` on $A\xrightarrow{1} A$. The test has structural map
$1_A$ followed by $A\to B$. The proof transports the parameter along the
identity on $A$ using the equality of the two structural maps to $B$.
Pullback sends the identity to the identity. The equivalence on arbitrary
tests from `HiggsFiberStack` then applies.

The application is to the geometric-point argument of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §4.15.1, pp. 85–86. Given a
`DiscProduct.ProductPresentation` of a functor $p$ into the original
groupoid, `ProductPresentation.atParameter` composes its equivalence with
`higgsFiberAtParameter`. In particular it applies to the diagonal groupoid
of `DiscProduct.loopPresentation`. The comparison on the initial category
of factors agrees with $p$ followed by the identity-test equivalence, by
whiskering the factorization isomorphism of the presentation
(`atParameterIso`). This computation concerns the identity test alone.
For example, taking $A$ to be the spectrum of an algebraically closed
field computes the groupoid at that field.
