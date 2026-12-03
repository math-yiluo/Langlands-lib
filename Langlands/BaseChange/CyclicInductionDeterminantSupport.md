# Determinant homogeneous tests for unramified induction

If `φ` on `GL_n(F)` is supported in determinant order `a`, its image
under the spherical induction homomorphism is supported where the
order of the determinant in `GL_m(E)`, multiplied by `d`, equals `a`.
Here `n = m d` and the fields have independent universes. In particular,
if `d` does not divide `a`, the induced test vanishes identically.

Multiplying the Satake parameter on the large group by `z` multiplies
the parameter on the smaller group by `z ^ d`. This follows degree by
degree in the Euler polynomial, using the expansion in `X ^ d`.
Satake separation gives the corresponding covariance for determinant
twists of the tests. Taking `z = 2`, a test of degree `a` is multiplied
by `2 ^ a`. If its image is nonzero at determinant order `k`, covariance
forces `2 ^ a = 2 ^ (d * k)`. Injectivity of real powers of `2` gives
`a = d * k`.

`areKappaMatching_of_not_dvd_determinantOrder` gives matching for
these tests when the extension is unramified. For a matrix in the
image of restriction of scalars, the determinant is a norm, so its
order over `F` is divisible by `d`. The order survives conjugation
and rank reindexing. The integrands therefore vanish on both sides
for every choice of compatible measures.

The covariance follows from the Satake substitution in Waldspurger,
*Sur les intégrales orbitales tordues pour les groupes linéaires*
(1991), II.3, p. 857. The zero identity applies to the matching
relation of Henniart–Herb, *Automorphic induction for GL(n)* (1995),
§7.8, pp. 169–170.
