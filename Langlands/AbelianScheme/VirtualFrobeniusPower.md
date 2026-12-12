# Powers of prime-to-\(p\) virtual Frobenius

`AbelianScheme.virtualFrobeniusP` composes relative Frobenius
\(A\to A^{(\varphi)}\) with a given isomorphism
\(A^{(\varphi)}\to A\) in the category with homomorphism groups
localized over \(\mathbf Z_{(p)}\).

`virtualFrobeniusP_pow_asHom` factors the \(n\)-th power through
the successive \(n\) base changes along \(\varphi\). The first map
is the composite of the relative Frobenius maps at the successive
twists. The second is the composite of the successive pullbacks
of the given isomorphism. The induction moves the accumulated
isomorphism past the next relative Frobenius using naturality for
prime-local homomorphisms.

This is the factorization used to compare virtual and genuine
Frobenius in Kottwitz, *Points on some Shimura varieties over finite
fields*, §10, Lemmas 10.6–10.7, pp. 405–406.
[Published article](https://doi.org/10.2307/2152772)
