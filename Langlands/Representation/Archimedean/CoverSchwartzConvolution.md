# Convolution of compactly supported Schwartz tests

`RealReductiveGroup.coverSchwartzTestConvolution` is the group convolution
\[
(a*b)(g)=\int a(h)b(h^{-1}g)\,d\mu(h)
\]
as an element of the Schwartz space on a finite central cover. The tests
are continuous and compactly supported and have the mixed Lie derivatives
and weighted integrability of that Schwartz space. The measure is a
left-invariant Borel measure finite on compact sets.

The proof uses the substitution \(h=xu\) to write the orbit value at
\((x,y)\) as the integral of \(a(x^{-1}h)b(h^{-1}y)\). Each left letter in a
mixed word differentiates the first factor, and each right letter
differentiates the second, preserving the order of the letters in each
factor. The derivative witnesses are invariant under simultaneous left
translation of both coordinates and vanish when their relative group
element lies outside the support of the corresponding test.
`hasDerivAt_integral_of_compact_support` differentiates the integrals
using domination on a fixed compact set near parameter zero. Evaluating
the witnesses at \((1,g)\) gives a convolution of two continuous
compactly supported functions. Continuity of the algebraic scale then
gives weighted integrability in every order.

This closure property applies to the positive convolution powers in the
proof of Lemma 12.6 of Bernstein and Krötz, *Smooth Fréchet Globalizations
of Harish-Chandra Modules*, §12.1.5.
