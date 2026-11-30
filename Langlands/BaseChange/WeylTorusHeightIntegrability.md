# Inverse powers of the height on a maximal torus of GLₙ

Let \(T\) be a rational maximal torus in \(\mathrm{GL}_n(F)\) for a nonarchimedean
local field \(F\) and \(n>0\). The sublevel sets of \(1+\sigma\) in \(T(F)\) have
polynomial volume for its Haar measure, where `matrixHeight` is Waldspurger's
logarithmic height for the identity embedding. The proof of
`WeylTorusHeightVolumeStatement` uses the Borel structure inherited from
\(\mathrm{GL}_n(F)\). The companion theorem `exists_integrable_matrixHeight_rpow_neg`
gives integrability of \((1+\sigma)^{-s}\) for every real \(s\) above the volume degree.

The characteristic-polynomial algebra of a regular semisimple element with
centralizer \(T(F)\) is a product of finite field extensions. Evaluation
identifies the algebra with the matrix commutant, and `WeylTorus.algebraUnitsEquiv`
identifies the commutant's units with \(T(F)\) as topological groups. The proof
chooses one base-field unit \(\pi\) of order \(-1\). In each factor, a power of
\(\pi\) rescales any unit into the compact annulus with spectral norm between
\(\|\pi\|^{-1}\) and \(1\). The image of the product of the annuli is a compact
set \(K\). Every torus point is a left translate of a point of \(K\) by the
image of a tuple \((\pi^{m_i})_i\).

The norm of the matrix and that of its inverse bound the scalar powers acting
on the nonzero coordinate idempotents. Submultiplicativity bounds the height of
the power tuple by the point's height plus a constant from the compact set.
The possible integer tuples therefore lie in a box whose side length is bounded
linearly in the height cutoff. Haar invariance bounds the volume by the number
of tuples times the mass of the compact set. The volume degree is the number
of field factors. The dyadic estimate
`HasPolynomialSublevelVolume.integrable_rpow_neg` applies to the continuous
weight \(1+\sigma\).

The estimate derives from the torus description in Henniart–Lemaire,
*Changement de base et induction automorphe pour GLₙ en caractéristique non
nulle* (2011), II.2.10, printed p. 71 (PDF p. 79), and the logarithmic height
in Waldspurger, *La formule de Plancherel pour les groupes p-adiques* (2003),
I.1, printed p. 242 (PDF p. 8). The integrable inverse power supplies a
weight on the noncompact torus domains in the Weyl integration step of
Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive
p-adic group* (1991), Corollary 3 to Theorem 2, printed p. 106 (PDF p. 117).
