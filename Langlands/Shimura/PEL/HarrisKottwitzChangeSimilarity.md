# Rational changes of virtual polarization and isogeny classes

Let $Z$ be a virtual reference for the regular rational entry $\gamma$ in
the Harris division case. Put $S=K[\gamma]$ and denote its involution by
$c$. Suppose $X$ and $Y$ realize changes $b$ and $b'$ on this same
reference, in the sense of `VirtualReference.ChangedBy`. Then
`VirtualReference.ChangedBy.isogenous_iff_equivalent` identifies polarized
rational isogeny of $X$ and $Y$ with `b.Equivalent ℚ b'`, equivalently
\[
 b' = a b c(x)x,\qquad a\in\mathbb Q^\times,\quad x\in S^\times.
\]
This gives the comparison of changes of form used in the description of
isogeny classes in Kottwitz, *Points on some Shimura varieties over finite
fields*, §17, for an explicitly identified commutative endomorphism
algebra. The statement assumes both markings and does not assert that a
change has a polarized realization.

`VirtualDatum.Similar` allows arbitrary rational forms at both ends.
Composition and inversion of similitudes give the transport through the
two markings, reducing the problem to two forms on $Z$. The map from
endomorphisms to forms by composing with the reference polarization is
injective. Clear the denominator of that polarization and cancel the
resulting isogeny with `localIsogenyInverse`.

By the commutant and faithfulness properties of $Z$, an intertwining
automorphism and its inverse give mutually inverse elements of $S$.
Conversely a unit $x$ acts as an intertwining automorphism. The adjoint
identity shows that pulling back the form with coefficient $b$ gives the
one with coefficient $b c(x)x$. Injectivity then gives the displayed
criterion, with $a$ the inverse similitude factor.

Finally, `harrisKottwitzVirtualChangeCommutant` moves the witness of
`Equivalent` into $\mathbb Q\otimes_{\mathbb Q} S$. The canonical
identification with $S$ gives the norm equation. In the reverse direction
embed $x$ into the tensor algebra of the division algebra and use its
commutation with the generator.
