# Linearity of the exceptional Eisenstein residue

The residue \(\theta(\cdot, f)\) of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59
(1984), §II.1, p. 113) is linear in the section \(f \in \mathcal F_0(\omega)\). The source takes this
for granted: the Eisenstein series is linear in \(f\) where it converges, and the analytic
continuation and the residue preserve linearity. The module
`Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLinearity` proves it for every family `Eis`
with the two defining properties of the continued Eisenstein series in
`KPExceptionalResidueProperties` and every residue `θ` with `IsKPExceptionalResidue`, provided the
residue filter (the neighbourhoods of `0` within the points of the domain of holomorphy `U` where
every normalizing L-function `Λ i j` is analytic at `n (ν_i - ν_j)`) is nontrivial. The main
theorem `IsKPExceptionalResidue.map_add_smul` obtains this from the meromorphy of every `Λ i j`
(`i < j`) on `ℂ` and the density of `U`. Some such hypothesis is needed: when the filter is trivial,
`IsKPExceptionalResidue` holds for every `θ`.

## Setting

`D` is restricted-product cocycle data over the tame adelic level of `GL_r(𝔸_K)` with coefficient
group `A`, `σ` a lift of `GL_r(K)` with `hσ`, `ω` a quasicharacter of `kpPowerCenterPreimage D c`
with `IsKPEisensteinCharacter` (for a character `ε` of `A`) and real exponent `l`
(`IsKPEisensteinExponent`), and `S = kpEisensteinSections D c σ hOpen hπ hA hσ ω` the space
\(\mathcal F_0(\omega)\). The family `Eis` satisfies

- `hchamber`: where \(\lambda + \operatorname{Re}\nu - \rho\) lies in the open dominant chamber
  (`IsKPEisensteinDominant (fun i => l i + (ν i).re)`), `Eis ν f` is the Eisenstein series
  `kpEisensteinSeries D σ (F ν)` of every flat family `F` through `f` (`IsFlatBorelFamily`);
- `hmero`: for every `f ∈ S` and `g`, the function `ν ↦ Eis ν f g` is meromorphic on `ℂ^r` and
  holomorphic on the open dense set `U` (`IsMeromorphicOn`).

## Results

- `kpEisensteinSeries_flatBorelFamily_smul`: at every parameter, the Eisenstein series of the flat
  family through `a • f` is `a` times that through `f` (the series is a `tsum`, and `tsum` commutes
  with multiplication by a constant without any summability assumption).
- `summable_kpEisenstein_flatBorelFamily`: in the open dominant chamber, the series of the flat
  family through a section `f ∈ S` converges absolutely at every point. The section is bounded by
  the spherical weight (`kpEisensteinSection_exists_norm_le_iwasawaWeight`), so the flat family is
  bounded by the spherical weight with exponents `λ + Re ν + ρ`
  (`HasKPEisensteinSphericalBound.flatBorelFamily`, module
  `Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion`), and the summable majorant of
  `exists_kpEisensteinSummableMajorant_of_sphericalBound` dominates the terms.
- `kpEisensteinSeries_flatBorelFamily_add`: in the open dominant chamber the Eisenstein series of
  the flat family is additive on `S`, since both series converge.
- `kpContinuedEisenstein_add` and `kpContinuedEisenstein_smul`: for `f, f' ∈ S`, `a ∈ ℂ`, `ν ∈ U`
  and every `g`, `Eis ν (f + f') g = Eis ν f g + Eis ν f' g` and `Eis ν (a • f) g = a * Eis ν f g`.
  Both sides are meromorphic in `ν` with domain of holomorphy `U` (`IsMeromorphicOn.add_sameDomain`,
  `IsMeromorphicOn.mul_const`), and they agree on the nonempty open dominant region
  (`isOpen_setOf_isKPEisensteinDominant`, `nonempty_setOf_isKPEisensteinDominant`) by `hchamber`
  applied to the flat families `flatBorelFamily` (`isFlatBorelFamily_flatBorelFamily`) and the two
  previous results. The identity theorem `IsMeromorphicOn.eq_of_eqOn_isOpen` gives equality on `U`.
- `IsKPExceptionalResidue.map_add` and `IsKPExceptionalResidue.map_smul`: if the residue filter
  (the neighbourhoods of `0` within the points of `U` where every `Λ i j` is analytic at
  `n (ν_i - ν_j)`) is nontrivial and `Eis` is additive, respectively homogeneous, in the section on
  `U`, then so is the residue `θ`. The two limits defining `θ (f + f')` and `θ f + θ f'` are limits
  of the same function along a nontrivial filter, and limits in `ℂ` are unique.
- `IsKPExceptionalResidue.map_add_smul` (**linearity of the residue**): if moreover every `Λ i j`,
  `i < j`, is meromorphic on `ℂ`, then
  `(∀ f ∈ S, ∀ f' ∈ S, θ (f + f') = θ f + θ f') ∧ ∀ a, ∀ f ∈ S, θ (a • f) = a • θ f`.
  The residue filter is nontrivial by `neBot_nhdsWithin_kpExceptionalResidueDomain`, as `U` is
  dense (from `hmero` at the zero section), and the two previous results apply.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770, §II.1, printed pp. 107–113: the Eisenstein series of sections of
  \(\mathcal F_0(\omega)\), their continuation and the residue \(\theta(g, f)\). The linearity is not
  stated there; the proof above is the standard argument by absolute convergence and analytic
  continuation.
