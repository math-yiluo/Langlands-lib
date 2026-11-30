# Parabolic descent for Harish-Chandra's Theorem 1.1: proof

The module `Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierDescentProof`
proves `Langlands.HarmonicAnalysis.RegularOrbitalFourierDescentStatement.{u, v}` (module
`RegularOrbitalFourierDescentStatement`) as the theorem
`Langlands.HarmonicAnalysis.regularOrbitalFourierDescent`, for independent universes `u` of the
field and `v` of the algebra.

For a nonarchimedean local field \(F\) of characteristic zero, a finite-dimensional semisimple
\(F\)-algebra \(A\), an idempotent \(e\in A\) with centralizer
\(M = \)`Subalgebra.centralizer F {e}` and an element \(X\in M\) that is regular in \(A\), the
theorem says: if `OrbitalFourierRegularityAt F M X` holds (for all data on \(M\), the Fourier
transform of the orbital distribution of \(X\) in \(M\) is given by a locally integrable
function), then `OrbitalFourierRegularityAt F A X` holds. No hypothesis is added: \(A\) may have
several simple factors with noncommutative division algebras, and \(e\) may be central.

## Proof

The proof is the term
`regularOrbitalFourierDescentReduction idempotentParabolicIwasawa`. It combines two results.

1. **Compact Iwasawa factorization.** `Langlands.HarmonicAnalysis.idempotentParabolicIwasawa`
   (module `IdempotentParabolicIwasawaProof`) proves `IdempotentParabolicIwasawaStatement`:
   for every idempotent \(e\) of a finite-dimensional semisimple algebra \(A\) over \(F\) with
   its module topology, there is a compact open subgroup \(K\le A^\times\) with
   \(A^\times = PK\), where \(P\) = `parabolicUnits F he` is the group of units \(p\) with
   \((1-e)pe = 0\).
2. **Descent from the factorization.**
   `Langlands.HarmonicAnalysis.regularOrbitalFourierDescentReduction` (module
   `RegularOrbitalFourierDescentReduction`) proves
   `IdempotentParabolicIwasawaStatement → RegularOrbitalFourierDescentStatement` with the same
   universes. Given the ambient data on \(A\), it builds the corresponding data on \(M\):
   the restricted invariant pairing, Haar measures on \(M^\times\) and on the centralizer of
   \(X\) in \(M^\times\) (identified with the centralizer of \(X\) in \(A^\times\) by
   `conjugationCentralizerEquiv`, since \(X\) is regular in \(A\)), and a compatible quotient
   measure. With the compact subgroup \(K\) of step 1 it forms the
   compactly averaged constant term \(f\mapsto f_P\) and obtains a positive finite scalar
   \(c\) with \(\mu^M_X(f_P) = c\,\mu^A_X(f)\), the convergence of the orbital integrals on
   \(M\), and the commutation \((\widehat f)_P = \widehat{f_P}\) for a suitable additive Haar
   measure on \(M\). The hypothesis on \(M\) gives a locally integrable density \(\theta\)
   with \(\mu^M_X(\widehat{f_P}) = \int_M \theta\, f_P\); the weighted pushforward of
   `IdempotentParabolicAveragedDensity` turns this into \(\int_A r\, f\) for a locally
   integrable \(r\) on \(A\), and \(c^{-1} r\) is the required density on \(A\).

## Source

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, source ID
`harish-chandra-1999-admissible-invariant-distributions` (PDF page = printed page + 15):
§1.2, Lemmas 1.4–1.7, printed pp. 6–8; §1.4, Lemma 1.13 and the induction step of the proof of
Theorem 1.1, printed pp. 9–11. Harish-Chandra derives the local summability of the Levi
distribution transferred by \(f\mapsto f_P\) (Lemma 1.13) through the Weyl integration formula;
the Lean proof instead pushes the weight \(\theta(Y)\) forward along the conjugation map
\((g, Y, Z)\mapsto g(Y+Z)g^{-1}\) on a compact open set of units times \(M\oplus eA(1-e)\), as
described in `IdempotentParabolicDensity` and `IdempotentParabolicAveragedDensity`.
