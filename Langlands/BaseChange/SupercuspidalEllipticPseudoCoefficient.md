# Elliptic pseudo-coefficients of supercuspidal representations

`Langlands.BaseChange.supercuspidalEllipticPseudoCoefficient` proves
`SupercuspidalEllipticPseudoCoefficientStatement.{u, uV, uW}`. For a characteristic-zero
nonarchimedean local field `F`, positive `n`, an irreducible supercuspidal representation `π`
of `GL_n(F)` with central character `χ`, and a Haar measure `μ`, it gives a Schwartz–Bruhat
function `f` with trace one on `π` and trace zero on every irreducible admissible representation
with central character `χ` that is inequivalent to `π`. The orbital integrals of `f` vanish at
every regular semisimple element that is not regular elliptic, for every right Haar measure on
its centralizer and every compatible quotient measure. The field and the two representation
carriers have independent universes.

## Lean proof

The theorem applies `supercuspidalEllipticPseudoCoefficientReduction` to
`cuspFormOrbitalVanishing`. The reduction obtains `f` from
`SupercuspidalCutoff.exists_cuspForm_pseudoCoefficient`. This construction restricts the
inverse-argument matrix coefficient `g ↦ ℓ(π(g⁻¹)s)` to the determinant valuation window
`0 ≤ ord_F(det g) < n`. The intertwining argument gives zero action on the inequivalent
representations with central character `χ`. The action on `π` has image in the line spanned by
`s`. Scaling the coefficient by the reciprocal of this nonzero trace gives trace one. The
Jacquet coinvariants of `π` along the unipotent radicals of proper parabolics vanish, giving
vanishing constant terms for the normalized function.

`cuspFormOrbitalVanishing` uses those constant terms to prove the orbital condition for the
same function and measure. It conjugates a regular semisimple element outside the regular
elliptic set into a proper two-block Levi. The change of variables on the unipotent radical of
the corresponding parabolic subgroup expresses each unipotent integral as a vanishing
constant term. A criterion using the compatible quotient measure identity then gives the
orbital vanishing.

## Sources

- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
  (1989), Chapter 1, Corollary 2.10, printed p. 18, constructs a fixed-central-character
  pseudo-coefficient in the twisted discrete-series setting. Its function is compact modulo the
  centre, acts by integration over the central quotient, and is tested on tempered
  `σ`-stable representations with the same central character. Lemma 2.12 (ii), printed p. 19,
  uses the descent in the proof of Proposition 2.7, printed p. 16, to obtain vanishing off the
  `σ`-elliptic set. Here the determinant window gives an ordinary compactly supported function
  on `GL_n(F)`, and the traces are tested on all the specified irreducible admissible
  representations.
- Kazhdan, *Cuspidal geometry of p-adic groups* (1986), Theorem K and §5, Proposition 3,
  printed pp. 7 and 28, give trace separation for a square-integrable representation among
  tempered irreducibles in the compact-centre setting. Proposition 3 starts with a unit-vector
  coefficient `f_π(g) = (π(g)v, v)` and takes `h_π` with `d_π⁻¹ f_π − h_π ∈ I(G)`, where `d_π`
  is the formal dimension. Its trace pairing uses `Tr ρ(h*)` with `h*(g) = h(g⁻¹)` as in §1.2,
  printed p. 8. The Lean construction uses the trace of the integrated action of the cut-off
  coefficient for the given Haar measure as its normalizing scalar.
- Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique
  non nulle* (2011), II.4.5 (1), printed pp. 86–88, gives the descent formula, with the ordinary
  specialization `E = F`, `σ = id` on p. 88. Its constant term vanishes for cusp forms.
  `cuspFormOrbitalVanishing` proves this vanishing consequence directly for the measures in
  the statement.
