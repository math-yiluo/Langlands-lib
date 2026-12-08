# Regular orbital density for discrete-series coefficients

`Langlands.RealReductive.DiscreteSeriesCoefficientOrbitalDensityStatement`
is the compact central character form of S13.4 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md).
The group satisfies `R.IsConnectedRealPoints` and the measure `μ` is Haar
on `⁰G = R.zeroGroup`. Fix a continuous character `χ` of `A_G` and a
continuous character `κ` of a compact subgroup `Z` of `⁰G` whose image
in `G` is central.

Let `π` be an irreducible discrete series with characters `χ⁻¹` on `A_G`
and `κ⁻¹` on `Z`. The predicate
`RealReductiveGroup.IsNormalizedInverseCoefficient` supplies the unit
`K`-finite vector `x` and formal degree condition for `d`. The function
`b(g) = d ⟨x, π(g⁻¹)x⟩` on `⁰G` is `normalizedInverseCoefficient`.
Let `φ ∈ TestFunction R χ` have covariance `φ(zg) = κ(z) φ(g)` on `⁰G`.
For `c ∈ ℂ`, set `f = φ|_{⁰G} + c b`. If the Bochner integral of `f Θ`
vanishes for every regular character `Θ` of every irreducible tempered `τ`
with characters `χ⁻¹` on `A_G` and `κ⁻¹` on `Z`, then
`orbitalIntegralOn measures f = 0` at each regular `γ ∈ ⁰G` and for every
`OrbitalMeasureData μ γ`.

The trivial subgroup gives the split-character form of S13.4. For the
Harris similitude group the compact subgroup is the norm-one part of the
centre. Together the split and norm-one conditions give the full central
character used by `HarrisNormOneCoefficientOrbitalDensity`. A finite
linear combination of covariant tests is a single covariant test, so
the family `φ + c b` covers the combinations in that density statement.

The underlying separation on the Schwartz space is S14.9, corresponding
to Arthur's Theorem 2 and Corollary (a), p. 388. Smooth compact tests on
`⁰G` are Schwartz. The square-integrable, `K`-finite coefficients of an
irreducible discrete series are Schwartz by the coefficient estimates in
S6.7. For the semisimple setting of this Schwartz assertion, see
Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966),
Lemma 65 and Corollary 1, p. 77.
[Arthur, *Harmonic analysis of invariant distributions* (1978), p. 388](https://www.math.toronto.edu/arthur/pdf/haofinvariant.pdf).

For the compact central character restriction, the inverse action of `π`
makes `b` transform by `κ`, so `f` does as well. If a tempered `τ` has the
inverse split character but fails the condition on `Z`, choose `z ∈ Z`
for which `τ(z)` differs from `κ(z)⁻¹`. For a compact test `q` with
covariance `κ`, Haar invariance gives
`τ(z) τ(q) = κ(z)⁻¹ τ(q)` on integrating over `⁰G`.
The closed kernel of `τ(z) − κ(z)⁻¹` is invariant under `G` by centrality.
Irreducibility makes it zero, hence `τ(q) = 0` and the regular character
pairing with `q` is zero. Apply this to compactly supported smooth
cutoffs of `f`, using cutoffs invariant under `Z` by compact averaging.
The cutoffs extend to split-character tests using `G = A_G × ⁰G`.
Integrability of `f Θ` for Schwartz `f` gives the zero pairing with
`f` by dominated convergence. Thus the vanishing tests in the compact
central character suffice for applying S14.9.
