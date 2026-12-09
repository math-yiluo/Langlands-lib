# Localization of the Harris–Kottwitz integer order

Let \(p\) be the prime of the datum, \(O\) its integer order
`HarrisKottwitzPrimeLocalDatum.integerOrder`, and \(O_{(p)}\) its given
prime-local order. The algebra equivalence `integerOrderLocalization` identifies
\(\mathbf Z_{(p)}\otimes_{\mathbf Z}O\) with \(O_{(p)}\).
On a pure tensor \(r\otimes a\), it sends \(r\otimes a\) to \(r\,a\)
using the inclusion \(O\to O_{(p)}\).

Multiplication by every integer prime to \(p\) is invertible on \(O_{(p)}\).
Every element of \(O_{(p)}\) has such a multiple in \(O\), and the inclusion is
injective. These facts give the localized-module property. The algebra map
defined by the tensor product agrees with the resulting linear equivalence on
pure tensors, so it is bijective. The same denominator argument shows in
`integerOrderLinearMap_ext` that a linear map from \(O_{(p)}\) into any
\(\mathbf Z_{(p)}\)-module is determined by its values on \(O\).

For an abelian scheme \(B/S\) with an actual ring action of \(O\),
`localizedIntegerOrderAction` composes that action with `endToEndP` and extends
scalars along the order equivalence. Its restriction to \(O\) is the original
action followed by localization of the endomorphisms. Base change commutes
with extension because the two pulled-back actions agree on \(O\), where
actual endomorphism pullback commutes with `endToEndP`.
On a chosen lift of a local basis element, the localized endomorphism is
the corresponding unit multiple of the action of that basis element.

This is the algebraic passage from integral endomorphisms to prime-to-\(p\)
endomorphisms in the relative PEL construction of Kottwitz, *Points on Some
Shimura Varieties over Finite Fields*, §5, and Lan, *Arithmetic
Compactifications of PEL-Type Shimura Varieties* (2008), §§1.4.1–1.4.3.
The construction here follows from the integer order's denominator property
and the universal property of the tensor product.
