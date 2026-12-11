# Smooth invariant approximations of a regular orbital integral

Module: `Langlands.Representation.RealReductive.RegularOrbitalApproximationStatement`,
namespace `Langlands.RealReductive`.

This file states the theorem and does not prove it.

## Statement

`RegularOrbitalApproximationStatement R`: let `R : RealReductiveGroup 𝔸 G` be the real points
of a connected reductive group over `ℝ` (`R.IsConnectedRealPoints`), with `G` connected as a
topological space, `⁰G = G` (`R.zeroGroup = ⊤`) and an elliptic regular element
(`R.IsEllipticRegular`: regular with compact centralizer in `⁰G`). For every Haar measure `μ`
on `⁰G`, every regular `γ ∈ ⁰G` and all orbital measure data `m : OrbitalMeasureData μ γ`
there are functions `ϕ n : G → ℂ`, smooth for the chart structure `R.expChartedSpace`, with

1. for every smooth, compactly supported `F : G → ℂ` whose orbital integrals
   `orbitalIntegralOn m' F` vanish at all regular `δ ∈ ⁰G` and for all orbital measure data
   `m'`: `∫_{⁰G} F ϕ_n dμ = 0` for every `n`;
2. for every smooth, compactly supported `F`: `∫_{⁰G} F ϕ_n dμ → orbitalIntegralOn m F`;
3. for every `φ : G → ℂ` continuous on `K` and invariant under conjugation by `K` on `K`, with
   `dk = R.maximalCompactHaar` (total mass one):
   * if `γ` is not elliptic regular, `∫_K φ ϕ_n dk → 0`;
   * if `γ = k` with `k ∈ K`, then `m(Z) · det(1 − Ad(k) | 𝔭) · ∫_K φ ϕ_n dk → φ(k)`, where
     `m(Z)` is the total mass of the centralizer measure `m.centralizer` and the determinant is
     written, as in `RegularizedMeasureOrbitalStatement`, as the determinant on `𝔤` of
     `1 − Ad(k) ∘ P`, `P` the projection onto `𝔭` along `𝔨`.

In words: the orbital integral at `γ` is the limit of the integrals against `ϕ_n`, each `ϕ_n`
annihilates the test functions with vanishing regular orbital integrals, and the same limit
applied to the measure `φ dk` on `K` gives `0` off the elliptic set and
`φ(k) / (m(Z) · det(1 − Ad(k) | 𝔭))` at `k ∈ K`.

## Source

Clozel–Labesse, *Orbital integrals and distributions* (2011), Theorem 2.2 (p. 109) and its
proof (pp. 109–110), for `θ = 1`. Under their Assumption 2.1 (here: a compact Cartan
subgroup), the orbital integral at a regular `δ` of a measure `μ = χ dk` on `K` with smooth
density is defined as a product of distributions with transverse wave front sets, equals the
limit of the orbital integrals of regularizations of `μ`, and is computed through the local
diffeomorphism `I_δ\G × I_δ → G`, `(x, t) ↦ x⁻¹ t δ x`, with Jacobian `J^G(tδ)`, against a
smooth function `ϕ_0` invariant under conjugation and supported near the orbit of `δ`. The
result is `O_δ(μ) = (J^K(δ_1) / J^G(δ_1)) χ(δ_1) vol(I_{δ_1}\K)` if `δ` has a conjugate `δ_1` in
`K` (`χ` invariant under `K`), and `0` otherwise. With `I_{δ_1} ⊆ K` one has
`J^G / J^K = det(1 − Ad(δ_1) | 𝔭)`, and `vol(I\K) = 1 / m(Z)` for `dk` of total mass one.

The functions `ϕ_n(x t x⁻¹) = β_n(t) / |D(t)|` on the conjugates of a small neighbourhood of
`γ` in its Cartan subgroup `T` (`β_n` an approximate identity at `γ` on `T`, `D` the Weyl
discriminant), and `0` elsewhere, realize these limits: the Weyl integration formula gives
`∫ F ϕ_n dμ = c ∫_T β_n(t) O_t(F) dt`, whence clause 1, and clause 2 follows from the
continuity of `t ↦ O_t(F)` on the regular set.

## Normalizations

The measures in clauses 2 and 3 are the Library's, and clause 3 uses the same Lean terms as
clause (iii) of `RegularizedMeasureOrbitalStatement` (`RegularizedMeasureOrbitalStatement.lean`).

* **Orbital measure data.** `OrbitalMeasureData μ γ` (`OrbitalIntegral.lean`) consists of a
  right-invariant Haar measure `m.centralizer` on the centralizer
  `Z = twistedCentralizer (MonoidHom.id ⁰G) γ` of `γ` in `⁰G` (the ordinary centralizer, by
  `twistedCentralizer_id` in `Langlands/TraceFormula/TwistedOrbital.lean`) and a measure
  `m.quotient` on the left coset space `Z\⁰G` with
  `IsCompatible Z μ m.centralizer m.quotient` (`Langlands/Analysis/Local/QuotientMeasure.lean`):
  `∫_{Z\⁰G} ∫_Z F(z x) dm.centralizer(z) dm.quotient(ẋ) = ∫_{⁰G} F dμ` for continuous,
  compactly supported `F` (`quotientAverage`, `IsCompatible.integral_formula`).
* **Orbital integral.** `orbitalIntegralOn m F = orbitalIntegral γ m.quotient F`
  (`OrbitalIntegral.lean`), the integral of `ẋ ↦ F(x⁻¹ γ x)` over `Z\⁰G` against
  `m.quotient` (`orbitalIntegral`, `twistedOrbitalIntegral` in
  `Langlands/TraceFormula/TwistedOrbital.lean`, with no normalization built in).
* **Mass of the centralizer.** `m(Z) = (m.centralizer Set.univ).toReal`, the same term as in
  `RegularizedMeasureOrbitalStatement`. For `γ = k ∈ K` regular, `Z` is compact by the
  hypothesis of an elliptic regular element (next section), so `m(Z)` is finite and positive.
* **Measure on `K`.** `dk = R.maximalCompactHaar` (`Induction.lean`), the Haar measure of total
  mass one (instance `isProbabilityMeasure_maximalCompactHaar`), the measure of `φ dk` in
  `RegularizedMeasureOrbitalStatement`.
* **Determinant.** The determinant on `𝔤` of `1 − Ad(k) ∘ P`, with `R.maximalCompactAdjoint k`,
  the projection `Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule` given by
  `R.isCompl_realKAlgebra_pSpace.symm`, and `R.pSpace.subtype`: the same term as in
  `RegularizedMeasureOrbitalStatement`. Since `Ad(k)` preserves `𝔨` and `𝔭`, it equals
  `det(1 − Ad(k) | 𝔭)`.

So clauses 2 and 3 use one choice `m` and give, for an `f` whose traces are those of `φ dk`,
`m(Z) · det(1 − Ad(k) | 𝔭) · orbitalIntegralOn m f = φ(k)`, which is clause (iii) of
`RegularizedMeasureOrbitalStatement` for the same `m`, once the integrals of `f ϕ_n` against
`μ` and of `φ ϕ_n` against `dk` agree. Both sides scale alike: replacing `m.centralizer` by
`c · m.centralizer` (`c > 0`) replaces a compatible `m.quotient` by `c⁻¹ · m.quotient`. Then
`orbitalIntegralOn m` is divided by `c` and `m(Z)` multiplied by `c`, and both products are
unchanged. In Clozel–Labesse's formula, the measure on `I_{δ_1}\K` is the quotient of `dk` by
the centralizer measure. Its total mass is `1 / m(Z)`, which gives the factor `m(Z)` in clause 3.

## On the hypothesis of an elliptic regular element

With a compact Cartan subgroup, the regular elements of `K` are elliptic regular, and a regular
element that is not elliptic regular has no conjugate in `K` near it; this gives the first case
of clause 3. Without a compact Cartan subgroup the statement fails: in `SL(3, ℝ)` a rotation
`k ∈ SO(3)` with eigenvalues `e^{±iθ}, 1` (`θ ∉ πℤ`) is regular, lies in `K` and is not
elliptic regular (its centralizer `SO(2) × ℝ_{>0}` is not compact), and `Ad(k)` fixes the
non-zero vector `diag(1, 1, −2)` of `𝔭` (in the basis where `k` rotates the first two
coordinates), so `det(1 − Ad(k) | 𝔭) = 0` and the second case of clause 3 would give
`φ(k) = 0` for every `φ`.
