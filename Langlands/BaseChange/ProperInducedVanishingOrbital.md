# Test functions killing properly induced twisted traces

The module `Langlands.BaseChange.ProperInducedVanishingOrbital` proves

`properInducedVanishingOrbital : ProperInducedVanishingOrbitalStatement.{u, v, uW}`.

Let `F` be a nonarchimedean local field of characteristic zero, `E` a field that is a cyclic
`F`-algebra with generator σ of order `l`, with its module topology, and `r : ℕ`. Let `μ`
be a Haar measure on `GL_{r+1}(E)` and `φ` a Schwartz–Bruhat function on `GL_{r+1}(E)`.
Suppose that for every block shape `B` of `r + 1` with at least two blocks and every
irreducible admissible σ-stable representation `Ξ` of `B.Levi E` on a carrier in `Type uW`
whose unnormalized smooth induction is irreducible, the twisted trace of that induction at
`φ` vanishes for every `SigmaIntertwiner`. Then the σ-orbital integrals of `φ` vanish at
every σ-regular element that is not σ-elliptic
(`SigmaOrbitalIntegralsVanishOffElliptic σ l μ ⇑φ`). This is Henniart–Lemaire, *Changement
de base et induction automorphe pour GLₙ en caractéristique non nulle* (2011), II.5.14,
Proposition 2 (2) (printed pp. 116–117), and Arthur–Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (1989), Chapter 1, Lemma 2.12 (ii) (printed
p. 19). The exact hypotheses are those of
[ProperInducedVanishingOrbitalStatement](ProperInducedVanishingOrbitalStatement.md).

## Proof

The theorem is `properInducedVanishingOrbital_of_descent_of_density` of
[ProperInducedVanishingOrbitalReduction](ProperInducedVanishingOrbitalReduction.md) applied
to two Library theorems:

- `twoBlockTwistedOrbitalDescent` (`Langlands.BaseChange.TwoBlockTwistedOrbitalDescent`),
  the pointwise descent of twisted orbital integrals to a two-block Levi subgroup
  (Henniart–Lemaire II.4.5 (1), printed p. 86);
- `twistedTemperedOrbitalDensity` (`Langlands.BaseChange.TwistedTemperedOrbitalDensity`),
  the twisted tempered density theorem at all σ-regular elements of `GL_m(E)`
  (Arthur–Clozel, Chapter 1, Proposition 2.7, printed pp. 15–17).

For a σ-regular element that is not σ-elliptic, descent writes the orbital integral as a
positive multiple of the twisted orbital integral, on a two-block Levi subgroup, of the
normalized twisted constant term of `φ`. The hypothesis on properly induced representations
gives the vanishing of the twisted traces of the constant term on tensor products of
irreducible admissible tempered σ-stable block representations
(`twistedDistribution_blockTensor_constantTerm_eq_zero`,
[ProperInducedTraceBridge](ProperInducedTraceBridge.md)), and density on the two blocks
(`leviTwistedTemperedOrbitalDensity`,
[LeviTwistedTemperedOrbitalDensity](LeviTwistedTemperedOrbitalDensity.md)) makes the Levi
orbital integral vanish.
