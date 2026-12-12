# Comparing genuine Frobenius values on a virtual Frobenius fibre

`AbelianScheme.IsIntegralAtRationalPrime` is integrality over the
image of \(\mathbf Z_{(p)}\) in a characteristic-zero field. An
element integral at \(p\) becomes integral over \(\mathbf Z\) after
multiplication by some integer prime to \(p\). If a power of \(p\)
also makes it integral, Bézout's identity makes the element itself
integral over \(\mathbf Z\).

Let a power of virtual Frobenius factor as a genuine Frobenius
power followed by a prime-local automorphism. For two characters
agreeing on virtual Frobenius, the ratio of their genuine Frobenius
values is the product of the values of the prime-local correction
and its inverse, taken under the two characters. These values are
integral at \(p\).

`character_genuineFrobeniusPow_arithmetic` applies the Weil
polynomial of genuine Frobenius to the character of its power.
Each complex embedding sends the character value to a number of
norm \(\sqrt{q}\), where \(q\) is the field cardinality to the
corresponding power. The value is integral. Dividing \(q\) by this
value gives an integral number because its image in a complex
embedding is the conjugate of the original value.

Consequently \(q\) times the ratio is integral, and \(q\) is a power
of \(p\). The ratio is integral at \(p\) and has norm one in each
complex embedding. Bézout's identity and Kronecker's theorem show
that a positive power of the ratio is one, as proved in
`exists_character_finiteModel_genuine_pow_eq`.

This is the character comparison in Kottwitz, *Points on some
Shimura varieties over finite fields*, §10, Lemmas 10.6–10.7,
pp. 405–406.
[Published article](https://doi.org/10.2307/2152772)
