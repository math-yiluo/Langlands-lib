# The determinant of the Galois conjugator for restriction of scalars

Apply the generator of the cyclic extension to each coordinate of \(E^m\).
In the block basis this is a block diagonal \(F\)-linear map. Applying the
generator to a scalar multiple shows that the map intertwines the
restriction of a matrix with the restriction of its Galois conjugate.

On one copy of \(E\), compute the determinant in a normal basis. A
nonidentity generator permutes that basis by one cycle of length \(d\).
Its determinant is \((-1)^{d-1}\), which also holds in degree one. The
determinant on the \(m\) copies is consequently \((-1)^{m(d-1)}\).
This is the sign in the Galois covariance of the transfer factor in
Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Lemma 4.3, printed p. 148: there `Δ(σ(γ)) = κ(det n_σ) Δ(γ)` for an
element `n_σ` of `G` inducing `σ` on `H`, and the proof reduces to
`det n_σ = (-1)^{m(d-1)}`, which is left to the reader. Remark 2 after
Proposition 3.11, printed p. 145, uses this covariance to simplify the
character identity at regular elliptic elements.
