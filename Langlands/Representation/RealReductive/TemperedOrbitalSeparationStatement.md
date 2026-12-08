# Separation of regular orbital integrals by tempered characters

`Langlands.RealReductive.TemperedOrbitalSeparationStatement` is S14.9 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md).
The proposition concerns `⁰G = R.zeroGroup` for a linear real reductive group
`R` with `R.IsConnectedRealPoints`. This is the scope of the real points of
a connected algebraic group and permits several real connected components.

Fix Iwasawa coordinates for the Schwartz weights, a Haar measure `μ` on
`⁰G`, and a continuous character `χ` of the split component `A_G`. Let `f`
belong to `RealReductiveGroup.schwartzSpace coordinates`. The spectral
hypothesis is that for every irreducible `τ` of `G` satisfying `IsTempered R τ μ`,
with each `a ∈ A_G` acting by the scalar `χ(a)⁻¹`, and for every
`Θ` satisfying `IsRegularCharacterFunction τ χ μ Θ`, the product `f Θ`
is `μ`-integrable and its integral is zero. The conclusion is
`orbitalIntegralOn measures f = 0` at each `γ ∈ ⁰G` with `R.IsRegular γ`,
for every `OrbitalMeasureData μ γ`. These data give the compatible measure
on the left cosets of the centralizer of `γ` in `⁰G`.

Arthur's Theorem 2 and Corollary (a), printed p. 388, give the ordinary
separation on the Schwartz space by annihilation of invariant tempered
distributions. Regular orbital integrals are among those distributions
(p. 384). In the split product `G = A_G × ⁰G`, a tempered representation on
`⁰G` is extended to `G` with the inverse split character `χ⁻¹`, while the
pairing and the measure are taken on `⁰G`.
[Arthur, *Harmonic analysis of invariant distributions* (1978), pp. 384–393](https://www.math.toronto.edu/arthur/pdf/haofinvariant.pdf).

The Cartan proof described in the design proceeds by descending split rank.
When the orbital integrals of higher rank vanish, the normalized orbital
integral extends to the ρ-cover of the current Cartan subgroup. Its Fourier
coefficients are combinations of the tempered character pairings.
Fourier uniqueness gives its vanishing, and the discriminant factor is
nonzero on the regular locus. The finite index of the Cartan subgroup in
the regular centralizer transfers this vanishing to the full centralizer
quotient. Shelstad, *Characters and inner forms of a quasi-split group over
ℝ* (1979), Lemma 5.3, printed pp. 40–41, proves the stable counterpart.
Bouaziz cites the ordinary analogue in his compactly supported density
result. [Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs*
(1994), Corollaire 3.3.2(c), p. 582](https://www.numdam.org/item/10.24033/asens.1701.pdf#page=11).
