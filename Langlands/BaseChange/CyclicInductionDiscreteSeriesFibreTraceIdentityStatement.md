# The trace identity on the Hecke fibres of a globalized discrete series (statement)

Module `Langlands.BaseChange.CyclicInductionDiscreteSeriesFibreTraceIdentityStatement`,
namespace `Langlands.BaseChange`. It contains two auxiliary definitions and one proposition
definition, and no proof:

- `Langlands.BaseChange.presentationComponentVia`;
- `Langlands.BaseChange.presentationComponentReindexed`;
- `Langlands.BaseChange.CyclicInductionDiscreteSeriesFibreTraceIdentityStatement.{u, v, uW}`.

It also declares five local instances, the additive group structures of the submodule types
`RationalInvariantFunctions`, `ContinuousRationalFunctions`, `FiniteSmoothRationalFunctions`,
`AutomorphicForms` and `LocalRealization.Space` (`Submodule.addCommGroup`), which the statement
needs to elaborate.

The universes are `u` for `F`, `v` for `E` and `uW` for the space of `τ`, as in
`CyclicInductionDiscreteSeriesSpectralComparisonStatement`. The number fields `K`, `L` live in
`Type`, and all spectral presentations in the module, those of the two auxiliary definitions
included, are taken at universe parameters `{0, 0}`.

## Auxiliary definitions

Both read a local component of a spectral presentation (`CuspidalSpectralPresentation`,
module `Langlands.Automorphic.CuspidalSpectralPresentation`) of a cuspidal realization on a
general linear group over an abstract local field.

- `presentationComponentVia Q w θ`: for a presentation `Q` of a cuspidal realization of
  `GL_{r+1}` over a number field `L` (with compact adele quotient), a finite place `w` of `L` and
  a ring isomorphism `θ : E ≃+* L_w` onto the completion `w.adicCompletion L`, the
  representation `g ↦ (Q.localComponent w).representation (GL_{r+1}(θ) g)` of `GL_{r+1}(E)` on
  the space of the local component at `w`. Here `GL_{r+1}(θ)` is
  `Matrix.GeneralLinearGroup.map θ`, `θ` applied to the matrix entries.
- `presentationComponentReindexed D v φ hn`: for a presentation `D` of a cuspidal realization
  of `GL_{n+1}` over a number field `K`, a finite place `v` of `K`, a ring isomorphism
  `φ : K_v ≃+* F` and a proof `hn : n + 1 = N`, the representation of `GL_N(F)` on the space of
  the local component at `v` obtained by first relabelling rows and columns along `n + 1 = N`
  (`GeneralLinear.reindex (finCongr hn)`, inverted) and then applying `φ⁻¹` to the matrix
  entries.

## Statement

The hypotheses are those of `CyclicInductionDiscreteSeriesSpectralComparisonStatement` with
`m = r + 1` (so the hypothesis `0 < m` is dropped), together with instances
`CompactSpace (AdeleQuotient K)` and `CompactSpace (AdeleQuotient L)` (the theorem
`Langlands.Global.compactSpace_adeleQuotient` proves this for every number field) and the
following further data:

- a natural number `n` with `hn : n + 1 = (r + 1) * d`, so that `GL_{n+1}` over `K` is the
  group `GL_{(r+1)d}` of the comparison;
- a finite place `w₀ : FinitePlacesAbove L v₀` of `L` above `v₀` with
  `hw₀ : ∀ w, w = w₀` (there is exactly one such place, since `K_{v₀} ⊗_K L` is isomorphic to
  the field `E`).

Write `θ : E ≃+* L_{w₀}` for the composite of `ψ⁻¹ : E ≃ K_{v₀} ⊗_K L` with
`tensorUniqueCompletion v₀ w₀ hw₀ : K_{v₀} ⊗_K L ≃ L_{w₀}` (module
`Langlands.BaseChange.CyclicGlobalizationPlaceComparison`). With the Borel σ-algebras on
`GL_{(r+1)d}(F)` and `GL_{r+1}(E)` and the local-field topologies of
`LocalFieldTopology`, the proposition asserts that there are:

1. Haar measures `μG` on `GL_{(r+1)d}(F)` and `μH` on `GL_{r+1}(E)`;
2. a cuspidal realization `T` of `GL_{r+1}` over `L` with a presentation `P` all of whose finite
   local components are irreducible and admissible
   (`CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents P`), such that the
   component at `w₀` read through `θ`, `presentationComponentVia P w₀ θ`, is equivalent to `τ`
   (`Nonempty (Representation.Equiv _ τ)`);
3. a type `I`, cuspidal realizations `ρ i` of `GL_{r+1}` over `L` with presentations `Q i`,
   admissibility proofs `hQ i` of `presentationComponentVia (Q i) w₀ θ`, coefficients
   `a : I → ℂ` and a number `a₀ : ℂ`, such that
   - `i ↦ (ρ i).isoClass` is injective;
   - every `Q i` has irreducible admissible finite local components;
   - for each `i`, for all but finitely many finite places `v` of `K`, the spectral systems of
     `P` and of `Q i` are defined at every place of `L` above `v` and have the same induced Euler
     polynomial at `v` (`SpectralSystem.inducedEulerPolynomial`, the hypothesis of
     `Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberStatement`);
   - for every `g : L ≃ₐ[K] L` some `ρ i` has the class of the `g`-conjugate of `T`
     (`T.isoClass.IsGaloisConjugate g (ρ i).isoClass`);
   - `a i = a₀` whenever `ρ i` is a Galois conjugate of `T`, and `a₀ ≠ 0`;
4. a type `J`, cuspidal realizations `Ξ j` of `GL_{n+1}` over `K` with presentations `D j`,
   admissibility proofs `hD j` of `presentationComponentReindexed (D j) v₀ φ hn`, operators
   `A j` on the spaces of the components `(D j).localComponent v₀` and coefficients
   `c : J → ℂ`, such that
   - `j ↦ (Ξ j).isoClass` is injective;
   - each `Ξ j` has unitary central character (`HasUnitaryCentralCharacter`), each `D j` has
     irreducible admissible finite local components, the spectral system of `D j` is an
     arithmetic weak induction of that of `P`
     (`SpectralSystem.IsArithmeticWeakInductionOf`: `n + 1 = (r + 1) · [L : K]` and, at all but
     finitely many places `v` of `K`, both systems are defined at `v` and at every place above
     it, all places above `v` are unramified, and the Euler polynomial of `D j` at `v` is the
     induced Euler polynomial of `P` at `v`), and
     `IsKappaIntertwiner κ (presentationComponentReindexed (D j) v₀ φ hn) (A j)` (`A j ≠ 0`
     and `Π(g) ∘ A j = κ(det g) · (A j ∘ Π(g))` for the representation `Π` of `GL_{(r+1)d}(F)`
     so obtained);
5. for every Schwartz–Bruhat `φ'` on `GL_{(r+1)d}(F)` with `IsRegularSupported φ'` and every
   Schwartz–Bruhat `f` on `GL_{r+1}(E)` supported in the elements `h` with
   `restrictionEmbedding b (r + 1) h` regular semisimple, such that
   `AreKappaMatching b κ σ₀ e₀ μG μH φ' f`, a complex number `s` that is the sum (`HasSum`) of
   both families

   `i ↦ a i · Character.distribution μH (presentationComponentVia (Q i) w₀ θ) (hQ i) f`,

   `j ↦ c j · twistedDistribution μG (presentationComponentReindexed (D j) v₀ φ hn) (hD j) (A j) φ'`.

The measures, the representations and the coefficients are fixed before the pair `(φ', f)` is
quantified. The proposition does not assert that the families `ρ` and `Ξ` exhaust the cuspidal
representations with the unramified data of `T`; `J` may be empty.

## Source and adaptation

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)*, Duke
Math. J. 78 (1995), 131–192, §§8.2–8.10 (printed pp. 173–177). The proposition is an
adaptation of the output of their global argument, not a statement printed there. In their
notation the global extension is `E/F` (here `L/K`), `H = GL(m)` and `G = GL(n)` with
`n = md` (here `m = r + 1`), and the global idele class character of `F` defining `E` whose
component at `v₀` is the given local character is written `κ` (§8.2); below it is written `η`,
a character of the ideles of `K` with component `κ` at `v₀` (transported along `φ`).

In §8.9 (printed pp. 176–177) the simple trace formula for `GL_m` over `L` (Lemma 7.2) and the
`η`-twisted simple trace formula for `GL_{md}` over `K` (Lemma 7.3), compared by Theorem 7.7
on matching global tests `f = ∏_v f_v` and `φ = ∏_v φ_v`, give the equality

`∑_ρ ∏_{v ∈ S} tr ρ_v(f_v) ∏_{v ∉ S} tr ρ_v(b_v φ'_v) = d ∑_π ∏_{v ∈ S} tr(π_v(φ_v) A_{π_v}) ∏_{v ∉ S} tr π_v(φ'_v)`.

Here `χ` is a fixed unitary idele class character of `K`, and `ρ` runs over the cuspidal
subrepresentations of `L²(GL_m(L) Z(𝔸_K) \ GL_m(𝔸_L), χ)`, where `Z(𝔸_K)` is the group of
scalar matrices with entries in the ideles of `K`, embedded in `GL_m(𝔸_L)` through the ideles
of `L`. These are the cuspidal representations of `GL_m` over `L` whose central character
`ω_ρ`, a character of the ideles of `L`, restricts to `χ` on the ideles of `K`; `ω_ρ` itself
is not fixed, and by the remark after Lemma 7.2 (printed p. 163) this space is the sum, over
all idele class characters of `L` extending `χ`, of the corresponding spaces with fixed full
central character. Further `π` runs over the cuspidal representations of
`GL_{md}` over `K` with central character `χ' = χ η^{md(d−1)/2}` and `π ⊗ η ≅ π`, `A_π` is the intertwining
operator of `π` induced by the operator `I_η` of multiplication by `η(det g)` on cusp forms
(§7.3), decomposed into local intertwiners `A_{π_v}` that are the identity on the spherical
vectors outside `S`, and for `v ∉ S` the map `b_v` is the homomorphism of spherical Hecke
algebras of §7.8 (with `φ_v` obtained from `φ'_v` by integration over the centre, §8.8). In
§8.10 the spherical `φ'_v`, `v ∉ S`, vary; the standard argument cited there (Jacquet and
Langlands, §15, and Flath, *A comparison of the automorphic representations of GL(3) and its
twisted forms*, §6) separates the sums according to the functionals on the restricted tensor
product of the spherical Hecke algebras of `K`, which gives, for each such `π`,

`d ∏_{v ∈ S} tr(π_v(φ_v) A_{π_v}) = ∑_ρ ∏_{v ∈ S} tr ρ_v(f_v)`,

the sum over the `ρ` whose functionals `φ'_v ↦ tr ρ_v(b_v φ'_v)`, `v ∉ S`, are those of `π`.
The proposition records this separated identity for one eigensystem, that of the cuspidal `T`
over `L` with `T_{w₀} ≅ τ` chosen in §8.7, and expresses the agreement of these functionals
through induced Euler polynomials at almost all places of `K`. Then:

- the side of `L` corresponds to the family `ρ`: the Galois conjugates of `T` have the induced
  unramified data of `T`, and the coefficient `a i` corresponds to `∏_{v ∈ S, v ≠ v₀} tr ρ_v(f_v)`,
  with the trace at `v₀` taken apart;
- the side of `K` corresponds to the family `Ξ`: `A j` corresponds to the local intertwiner
  `A_{π_{v₀}}` and `c j` to `d ∏_{v ∈ S, v ≠ v₀} tr(π_v(φ_v) A_{π_v})`;
- at `v₀` the tests are an arbitrary matching pair `(φ', f)`, read on `GL_{(r+1)d}(F)` and
  `GL_{r+1}(E)` through `φ` and `θ`, and the local traces at `v₀` are taken with the Haar
  measures `μG`, `μH` of the conclusion;
- `a₀ ≠ 0` corresponds to §8.7, where `T` is found with `tr T_v(f_v) ≠ 0` at every place `v`
  of `S`.

The proposition differs from the source in the following respects. The identity is not
specialized to one `Π`: no cuspidal `Π` over `K` need occur, and then the side of `K` is the
empty sum. No central character is fixed: the printed ranges of `ρ` (central character
restricting to `χ` on the ideles of `K`) and of `π` (central character `χ'`) are replaced by
the conditions on the Euler polynomials of the presentations listed above, and of the central
characters the proposition asks only that each `Ξ j` has unitary central character. The family
over `L` is not identified with the Galois conjugates of `T`; that is
`InducedEulerCuspidalFiberStatement`, while the printed Lemma 8.11 identifies the `ρ` attached
to a given `Π`. At the top of printed p. 178, Henniart–Herb deduce from (8.10) an equality of
single products over `S`, using Lemma 8.11 and the invariance `tr T_v^g(b_v φ_v) = tr T_v(b_v φ_v)`
of the unramified traces under conjugation; the proposition asks instead only that the
coefficients agree on the conjugates of `T` and that their common value `a₀` is nonzero. Tests
on the side of `L` at the places of `S` other than `v₀` that are averaged over `Gal(L/K)` give
conjugate representations equal coefficients, and by §4.4, Remark 2 (printed p. 149) a test
matching some function has Galois-invariant orbital integrals, so its average has the same
orbital integrals; the proposition does not fix the tests from which a proof obtains the
equality and the nonvanishing. The tests at `v₀` are compactly supported Schwartz–Bruhat
functions with the regular supports of `CyclicInductionDiscreteSeriesSpectralComparisonStatement`,
instead of functions transforming under the centre by a character (§8.12 passes between the
two). The pseudo-coefficient of `τ` (§8.3) serves only to select `T` (§8.7).

## Intended use

The proposition is shaped as the global input of
`CyclicInductionDiscreteSeriesSpectralComparisonStatement` (this module does not carry out the
deduction). The remaining steps there are local or concern the fibre:
`InducedEulerCuspidalFiberStatement` identifies the family over `L` with the Galois conjugates
of `T`; the components at `w₀` of these conjugates, read through `θ`, are the conjugates
`τ ∘ GL_{r+1}(σ₀^j)` (the hypothesis on `ψ` carries `id ⊗ σK` to `σ₀`); strong multiplicity
one leaves at most one `Ξ j`; and the unitarity and genericity of the local components of a
cuspidal representation with unitary central character
(`Langlands.Automorphic.cuspidalUnitaryLocalUnitarity`,
`Langlands.Automorphic.CuspidalSpectralPresentation.exists_generic_at_completion`) give the
properties of `π`.
