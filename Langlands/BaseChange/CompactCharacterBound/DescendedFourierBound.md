# A weighted bound for the descended slice distribution near zero

This module carries Harish-Chandra's weighted Lie-algebra bound through the semisimple descent
of characters of the cyclic extensions of `GL_n`. Its main result, `cyclicDescendedLocalBound`,
proves `CyclicGLDescendedLocalBoundStatement` from `LieAlgebraFourierBoundStatement` (module
`Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundStatement`).

## Statement

`CyclicGLDescendedLocalBoundStatement.{u, v, w}` uses the setting of the semisimple descent
`CyclicGLDescendedLocalDensityStatement` (module
`Langlands.BaseChange.TwistedCharacter.DescendedLocalDensityReduction`), whose data
`cyclicGLSemisimpleDescent` (module `Langlands.BaseChange.TwistedCharacter.CyclicSemisimpleDescent`)
supplies, and has the same hypotheses:

- `F` is a nonarchimedean local field of characteristic zero, `E` is a cyclic `F`-algebra for
  `σ` of degree `l`, and `H = CyclicGLSemidirect σ _ n` is `GL_n(E) ⋊ ℤ/l`;
- `π` is an irreducible admissible representation of `H`, `s ∈ H` is adjoint semisimple, and
  `ν` is a Haar measure on `H`;
- `α = cyclicAdjointAlgEquiv s`, `S = adjointFixedAlgebra α` is its centralizer algebra and
  `U = adjointConjugationDomain α`;
- `ρ` is an additive Haar measure on `S`, `P` is a test pushforward along the conjugation map
  `adjointConjugationOnUnits α : GL_n(E) × U → GL_n(E)`, and the character of `π`, moved to the
  coset `GL_n(E) s`, satisfies `D ∘ P = μ ⊗ T` for a distribution `T` on `U`;
- `T₀` is a conjugation-invariant distribution on `S`, supported in a clopen `C ∋ 0` with
  `C ⊆ U`, which agrees with `T` on tests supported in `C`.

The conclusion is: for every neighbourhood `V₀` of `0` in `S` there are an open `Y ⊆ C`
containing `0` and a constant `Cb` such that every `y ∈ Y` equals `exp Z - 1` for some
`Z ∈ V₀`, and whenever `T₀` equals `c • ρ` on the tests supported in some open `N ∋ y`,

> `‖c‖ |η_S(Z)|_F^{1/2} ≤ Cb`.

Here `η_S = adjointEta F` is Harish-Chandra's discriminant on `S`, the coefficient of `t^ℓ` in
`det(t - ad Z)` with `ℓ` the rank, and `|·|_F` is `LocalField.residueNormalizedAbsoluteValue F`.

## Origin

The statement is the descended form of Harish-Chandra's local boundedness of `|D|^{1/2} Θ`
near a semisimple point (*Admissible invariant distributions on reductive p-adic groups*, notes
by DeBacker and Sally, 1999, Theorem 16.3, printed p. 75). In §21 (printed pp. 85–86),
Lemma 21.2 and Howe's theory (Corollary 11.4, printed p. 60) give an invariant distribution
`τ` on the Lie algebra of the centralizer, with support compact modulo conjugation, such that
the descended character agrees with the Fourier transform `τ̂` on a lattice around zero.
Theorem 4.4 (3), printed p. 31, bounds `|η|^{1/2}` times the density of `τ̂`. This module
states the consequence for the slice distribution `T₀` that the Library's descent produces,
in exponential coordinates.

## Proof

1. `exists_fourierRestrictionDensity_reflect`: if the Fourier transform of `D` agrees with `S`
   on the tests invariant under the annihilator of a subgroup `L`, and `Ŝ` has density `θ`,
   then on tests supported in `L` the distribution `D` has the density `c⁻¹ θ(-x)`, where
   `c > 0` is the Fourier inversion constant. This is the Library's Fourier restriction step
   with the density written out.
2. `exists_bounded_density_on_subgroup_of_fourierAgreement` applies
   `LieAlgebraFourierBoundStatement` to `S` and uses step 1. The bound passes to the reflected
   density because `|η(-x)| = |η(x)|` (`residueNormalizedAbsoluteValue_adjointEta_neg`, from
   `adjointEta_smul`).
3. `norm_mul_le_of_integral_eq_const_mul`: if a density `θ` represents `c • μ` on an open `N`
   and `‖θ‖ w ≤ C` on `N` for a continuous nonnegative weight `w`, then `‖c‖ w(x₀) ≤ C` at
   each `x₀ ∈ N`. The proof integrates `θ` against the characteristic function of a small
   compact open set on which `w` stays large.
4. `cyclicDescendedLocalBound` follows the proof of `cyclicDescendedDensityFromFourier`
   (module `Langlands.BaseChange.TwistedCharacter.CyclicDescendedDensityFromFourier`).
   - `adjointExponentialCutoff` gives an exponential cutoff `Dexp` of `T₀`: a
     conjugation-invariant distribution on `S` that corresponds to `T₀` through the
     exponential chart near `0`. Let `Df` be its Fourier transform, `Df g = Dexp(ĝ)` for the
     trace pairing of `S`. It is again conjugation invariant (`fourierConjugation`).
   - Let `L` be a small closed ball around `0` in `S`, an open compact subgroup, and `L'` its
     annihilator. `cyclicDescendedFourierVanishing` gives `b > 0` such that `Df` vanishes on
     the lattice-coset tests `latticeCosetTest L' … x` whose centres `x` satisfy `‖x‖ > b` and
     lie outside the characteristic cone `characteristicCone F δ`.
   - Howe's restriction (`characteristicHoweRestriction`) then gives a compact open subgroup
     `M`, a compact set `ω` and `Dsmall ∈ invariantSupportedIn ω`. So `Dsmall` is conjugation
     invariant and supported in the closure of the conjugation saturation `⋃_u u ω u⁻¹`, and
     `Df g = Dsmall g` for every test `g` invariant under translation by `M`.
   - Let `J` be the annihilator of `M`. Its annihilator is `M` again
     (`compactOpenDoubleAnnihilator`), so the tests invariant under the annihilator of `J` are
     the `M`-invariant ones. Step 2, with `D = Dexp`, `S = Dsmall` and the subgroup `J`, uses
     the Fourier inversion of step 1. It gives a density `θ` of `Dexp` on the tests supported
     in `J`: the reflected and rescaled density `c⁻¹ Θ(-x)` of the Fourier transform of
     `Dsmall`. The product `‖θ‖ |η_S|^{1/2}` is bounded on every compact set, in particular
     on a closed ball around `0` inside `J`.
   - Through the exponential chart of `exponentialCongruenceHaar`, `T₀` near `exp Z - 1`
     corresponds to `Dexp` near `Z`, and the Haar measures match. So `T₀ = c • ρ` near
     `y = exp Z - 1` means that `θ` represents `c • ρ` near `Z`. Step 3 with the weight
     `|η_S|^{1/2}` gives the bound. `integral_openEmbeddingTestExtension` moves integrals
     through the chart.
