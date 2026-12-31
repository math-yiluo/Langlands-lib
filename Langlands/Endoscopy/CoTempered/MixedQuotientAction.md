# Whittaker normalization on spanning quotients

The argument concerns a quotient \(p:I\to B\) spanning the space of ordinary
intertwiners. Postcomposing with an isomorphism transports this property
(`SpanningQuotient.transfer`). If one surjection intertwines specified linear
actions, every map does (`SpanningQuotient.all_maps`). Indeed, the surjection
is a scalar multiple of the spanning map, and a zero scalar would make the
target zero.

In `ArthurNormalized.quotient_action`, \(B\) is an ordered model with
the label of the given Arthur row. Use `orderedEquiv` to transport the
spanning quotient to Arthur's standard module. Write \(U\) for its action
and \(S\) for the given action on \(I\). Both implement the same twist,
so \(U^{-1}pS\) is an ordinary intertwiner. Consequently \(pS=cUp\).

Let \(\ell\) be the nonzero Whittaker functional in the normalization of
\(U\). Its pullback \(\ell p\) is a Whittaker functional on \(I\), fixed
by \(S\) by hypothesis. Applying \(\ell\) to the equation shows
\((c-1)\ell p=0\). Surjectivity of \(p\) gives \(c=1\). Composing with
Arthur's projection onto the head now gives a surjective intertwiner that
respects the given actions. This calculation takes place on the standard
module and needs no genericity of its head.
