# Trace descent for fixed Lie classes

Let \(K=F^{\mathrm{ur}}\), with integers \(\mathcal O_K\). For an affine
group scheme \(G\) locally of finite type over the nonarchimedean local
field \(F\), `exists_baseChange_sub_mem_of_conjugate_sub_mem` takes an
\(\mathcal O_K\)-submodule \(N\) of the generic Lie algebra over \(K\).
If a vector \(X\) has \(\sigma X-X\in N\) for every coefficient
automorphism, the theorem gives a vector \(Y\) over \(F\) with
\(Y_K-X\in N\). The apartment-lift form of the same result is
`exists_baseChange_sub_mem_of_conjugate_sub_mem_unramified`.

The proof uses `Lie.finiteCoordinates`, whose naturality makes
coefficient extension and conjugation act coordinatewise. The finitely
many coordinates of \(X\) lie in a finite Galois unramified
extension \(E/F\) inside \(K\). The unramified trace lemma and
localization of trace give \(a\in\mathcal O_E\) of field trace one.
For each \(\tau\in\operatorname{Gal}(E/F)\), lift \(\tau\) to \(K\)
and weight the conjugate of \(X\) by \(\tau(a)\). These integral weights
sum to one, so the weighted sum differs from \(X\) by an element of \(N\).
Its coordinates are the traces \(\operatorname{Tr}_{E/F}(aX_j)\).
They define \(Y\) over \(F\) and identify the sum with \(Y_K\).
In `genericLieGaloisConjugate_baseChangeMap`, functoriality of the Lie
kernel under coefficient homomorphisms shows that conjugation fixes
each extended vector.

This trace calculation gives the additive fixed-class descent used in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
proof of Theorem 13.5.1, printed p. 476, PDF p. 507. The registered book is
`kaletha-prasad-2023-bruhat-tits-new-approach` (SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).
