# Integral perfectness of the prime-adic Weil pairing in every characteristic

Let \(A/S\) be an abelian scheme with the dual data of the Library's Weil pairing
construction, let \(p\) be a prime and let \(s:\operatorname{Spec}K\to S\) be a point with
\(K\) algebraically closed and \(p\ne 0\) in \(K\); the characteristic of \(K\) may be any
prime different from \(p\). This module proves that the prime-adic Weil pairing
\(T_pA\times T_pA^\vee\to\mathbb Z_p(1)\) is perfect at \(s\): a rational dual vector
\(y\in V_pA^\vee\) that pairs into \(\mathbb Z_p(1)\) with every vector of \(T_pA\) lies in
\(T_pA^\vee\).

The module `Langlands.AbelianScheme.Tate.WeilPrimeIntegralPerfectness` proves the same
equality, `primeWeilIntegralDual_eq_integralImage`, under the hypotheses that every positive
integer is a unit on \(S\) and that \(K\) has characteristic zero, by passing through the full
adelic Tate module. The proof here uses only the levels \(p^N\).

## Declarations

- `TateTwist.level_nsmul_eq_zero`: the group of \(n\)-th roots of unity is killed by
  \(n\).
- `TateTwist.toRational_injective`: the integral prime twist \(\mathbb Z_p(1)\) embeds in its
  rationalization, since it has no \(p\)-torsion.
- `primeWeilIntegralDual_eq_integralImage_of_ne_zero`: the prime Weil dual lattice
  `primeWeilIntegralDual … p (Over.mk s)` equals the integral image of \(T_pA^\vee\) whenever
  \((p : K)\ne 0\).
- `primeRationalWeilAlongHom0BilinearMap_integral_iff_of_ne_zero`: for a rational
  homomorphism \(\lambda\) from \(A\) to its dual, \(y\) pairs integrally with \(T_pA\) along
  \(\lambda\) exactly when \(\lambda(y)\) lies in \(T_pA^\vee\).
- `primeRationalWeilAlongHom0BilinearMap_selfDual_of_homP_of_ne_zero`: for a prime-to-\(p\)
  quasi-isogeny \(\lambda\) to the dual, in particular a polarization of degree prime to
  \(p\), the lattice \(T_pA\) is self-dual for the pairing along \(\lambda\). These two results
  repeat `primeRationalWeilAlongHom0BilinearMap_integral_iff` and
  `primeRationalWeilAlongHom0BilinearMap_selfDual_of_homP` with the characteristic-zero
  hypotheses replaced by \((p:K)\neq 0\).

## Proof of perfectness

Let \(y\) pair integrally with \(T_pA\). Some nonzero \(c\in\mathbb Z_p\) carries \(y\) into
the integral image, and writing \(c=v\,p^N\) with \(v\) a unit gives \(z'\in T_pA^\vee\) with
\(p^N y = z'\). For every \(x\in T_pA\) the pairing of \(x\) with \(z'\) is \(p^N\) times an
element of \(\mathbb Z_p(1)\); this uses the injectivity of \(\mathbb Z_p(1)\) into its
rationalization. So its level-\(p^N\) coordinate, which is the finite Weil pairing
\(e_{p^N}(x_N, z'_N)\), vanishes. Evaluation \(T_pA\to A[p^N](K)\) is surjective because the
points of \(A\) over \(K\) are \(p\)-divisible (`algClosedPointDivisibility`). The finite
Weil pairing at level \(p^N\) is nondegenerate because \(p^N\ne 0\) in \(K\)
(`geometricFiniteWeilNondegeneracy`). Together these give \(z'_N=0\), so
`exists_smul_eq_of_evaluation_eq_zero` writes \(z'=p^N w\) with \(w\in T_pA^\vee\), and
\(y=w\) because \(p^N\) is invertible in \(\mathbb Q_p\). The converse inclusion is the
compatibility `primeRationalWeilBilinearMap_toRational` of the rational and integral
pairings.
