# Finite-place coordinates of the ordinary block-swap section

`blockSwapTwistedKernel` evaluates the parameter-twisted section at
\(w u'(Y)g\), where \(Y\) is the rectangular matrix coordinate of the
integration radical for the block swap. The right integral invariance of
the section is preserved by the twist because the adelic height is right
invariant on the standard compact subgroup.

Suppose both \(Z_v\) and \(g_v\) are integral. The proof of
`exists_blockSwapLocalFiber_twistedKernel` removes the component at \(v\)
of the base point \(w u'(Z)g\). At the resulting point \(h\) that component
is the identity. The fiber at \(X\) is then the section evaluated at \(h\)
with \(w u'(X)\) inserted at \(v\). The extra factor from \(Z_v\) and \(g_v\)
is integral and acts trivially on the right. The same invariance and
the additive law for \(u'\) give invariance under integral translations of \(X\).

`twisted_blockAt_compactLevi_mul` transports the action \(X\mapsto aXb^{-1}\)
of the compact target Levi to left translation by the source diagonal
blocks \((b,a)\). The proof uses the block Weyl identity, right invariance
under the exchanged diagonal blocks, and commutation of \(h\) with matrices
supported at \(v\).

These coordinate identities apply to the unramified block-swap integral in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1, pp. 606–607.
