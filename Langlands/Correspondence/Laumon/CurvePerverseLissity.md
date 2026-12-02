# Laumon's lissity criterion for perverse sheaves on a curve

Module `Langlands.Correspondence.Laumon.CurvePerverseLissity`, namespace
`Langlands.Henniart.Laumon`. It proves

- `curvePerverseLissity : CurvePerverseLissityStatement`

in the universe `u` of the statement, using only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`. The statement `CurvePerverseLissityStatement` is in
`Langlands.Correspondence.Laumon.FourierRanks`. It is G. Laumon, *Transformation de Fourier,
constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987),
Lemme (2.2.1.1), p. 155.

## Statement

`k` is a finite field, `ℓ` a prime with `ℓ ≠ char(k)`, and `X` a smooth, integral, separated
curve of finite type over `k` (`SmoothOfRelativeDimension 1`, `IsIntegral`, `IsSeparated`,
`LocallyOfFiniteType` and `QuasiCompact`). `K` is a bounded constructible complex on `X` with
coefficients in `ℚ̄_ℓ` (an object of `Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧`) whose Weil
realization on the geometric fibre is perverse (`WeilComplex.IsCurvePerverse`). For every closed
point `z` of `X`, with the local terms `r(K)` (`genericRank`), `r_z(K)` (`stalkRank`) and
`a_z(K)` (`totalConductor`) of Laumon (2.2.1):

- `a_z(K) ≤ r(K) - r_z(K)` and `r(K) - r_z(K) ≤ 0`;
- the following are equivalent: (i) the geometric stalk of `𝓗⁰` of the Weil realization at `z`
  vanishes (`stalkDimension k ℓ X K 0 z = 0`) and `𝓗⁻¹K` is lisse on an open containing `z`;
  (ii) `a_z(K) = 0`; (iii) `r_z(K) = r(K)`; (iv) `K` is lisse at `z` (`IsLisseAtPoint`: every
  `𝓗ⁱK` is lisse on one open containing `z`).

## Proof

The theorem is `curvePerverseLissityStatement_of_inputs` of
`Langlands.Correspondence.Laumon.CurvePerverseLissityReduction` applied to proofs of its three
hypotheses:

| Hypothesis | Proof | Module |
|---|---|---|
| `LocalTermsStatement` (the local terms of (2.2.1) are well defined) | `localTermsStatement` | `Langlands.Correspondence.Laumon.LocalTermsProof` |
| `ClosedStalkVanishingStatement` (a cohomology sheaf whose geometric stalks vanish at the closed points of an open restricts to zero on it) | `closedStalkVanishing` | `Langlands.Correspondence.Laumon.ClosedStalkVanishingProof` |
| `PunctualFreeSpecializationStatement` (for a cohomology sheaf without nonzero Weil subsheaves of finite support, the geometric stalk at a closed point has dimension at most the generic rank, with lissity near the point in case of equality) | `punctualFreeSpecialization` | `Langlands.Correspondence.Laumon.PunctualFreeSpecialization` |

The page `CurvePerverseLissityReduction.md` describes how the reduction combines them; it
follows Laumon's proof, which derives the lemma from the description of perverse sheaves on a
curve in [BBD] §4.0, pp. 101–102 (A. A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux
pervers*, Astérisque 100, 1982): `𝓗⁰` has punctual support, `𝓗⁻¹` has no nonzero sections with
punctual support, and the other cohomology sheaves vanish.
