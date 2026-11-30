# Harish-Chandra's Theorem 4.4: local summability on the Lie algebra of `Aˣ`, proof

The module `Langlands.HarmonicAnalysis.UnitConjugation.FourierRegularityProof` proves the
proposition `Langlands.HarmonicAnalysis.LieAlgebraFourierRegularityStatement.{u, v}` of
`Langlands.HarmonicAnalysis.UnitConjugation.FourierRegularityStatement` as the theorem
`Langlands.HarmonicAnalysis.lieAlgebraFourierRegularity`. The statement is used unchanged, no
hypothesis is added, and the universes `u` of the field and `v` of the algebra are independent.

The statement: let `F` be a nonarchimedean local field of characteristic zero and `A` a
finite-dimensional semisimple `F`-algebra with its module topology and Borel σ-algebra; `A` may
be a finite product and its simple factors need not be split. Let `ψ` be a nontrivial continuous
unitary character of `F`, `B` a symmetric nondegenerate bilinear form on `A` invariant under
conjugation by `Aˣ`, `μ` an additive Haar measure on `A` and `ω ⊆ A` a compact set. For every
distribution `T` on `A` (a linear functional on the Schwartz–Bruhat functions) which is invariant
under conjugation and supported in the closure of `⋃_u u ω u⁻¹`, there is a function `Θ : A → ℂ`,
locally integrable for `μ`, with `T̂(f) = ∫ Θ(X) f(X) dμ(X)` for every Schwartz–Bruhat function
`f`, where `T̂(f) = T(f̂)` and `f̂(Y) = ∫ ψ(B(Y, X)) f(X) dμ(X)`.

## Source

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, source ID
`harish-chandra-1999-admissible-invariant-distributions`, §4, Theorem 4.4 (Theorem 3), printed
p. 31, clause (1) with the local summability, for `G = Aˣ` and its Lie algebra `A`. The module
does not prove the other clauses of Theorem 4.4.

## Proof

The theorem is the term

`lieAlgebraFourierRegularityReduction lieAlgebraHoweFiniteness lieAlgebraRegularOrbitalDensity
  lieAlgebraConjugationDomain regularOrbitalFourierRegularity`.

`lieAlgebraFourierRegularityReduction` (module `FourierRegularityReduction`) proves
`LieAlgebraFourierRegularityReductionStatement.{u, v}`, the implication from four statements to
`LieAlgebraFourierRegularityStatement.{u, v}`, all at the same universes. It is Harish-Chandra's
derivation in §4, printed pp. 30–31. Lemma 4.3 puts `ω` in a clopen conjugation-invariant set
`D` inside the saturation of a compact set `ω₀`. By Lemma 4.1 and Theorem 3.1, a test function
whose orbital integrals vanish at the regular elements of `D` is killed by `T`. On the test
functions invariant under an open subgroup `L`, the restrictions of the distributions supported
in the closure of the saturation of `ω₀` form a finite-dimensional space by Howe's theorem, so
duality in finite dimension shows that `T` agrees there with a finite linear combination of
orbital distributions of regular elements of `D` (Corollary 4.2). By Theorem 1.1 the Fourier
transform of such a combination is a locally integrable function. A test function supported in
a compact open subgroup `M` has Fourier transform invariant under the annihilator `L` of `M`, so
`T̂` has a locally integrable density on `M`, and these local densities are glued.

The four arguments are theorems of the Library, each proving its statement at universes
`{u, v}` with no hypothesis:

- `lieAlgebraHoweFiniteness` (module `HoweFinitenessProof`) proves
  `LieAlgebraHoweFinitenessStatement`, Howe's finiteness theorem (Harish-Chandra's Theorem 12.1,
  printed p. 62): for a compact `ω` and an open additive subgroup `L` of `A`, the restrictions
  to the `L`-invariant test functions of the invariant distributions supported in the closure
  of the saturation of `ω` form a finite-dimensional space.
- `lieAlgebraRegularOrbitalDensity` (module `RegularOrbitalDensityProof`) proves
  `LieAlgebraRegularOrbitalDensityStatement`, Theorem 3.1 (printed p. 17): a test function
  whose regular orbital integrals all vanish is killed by every invariant distribution.
- `lieAlgebraConjugationDomain` (module `ConjugationDomainProof`) proves
  `LieAlgebraConjugationDomainStatement`, Lemma 4.3 (printed p. 31): every compact `ω ⊆ A` lies
  in an open, closed, conjugation-invariant set contained in the saturation of a compact set.
- `regularOrbitalFourierRegularity` (module `RegularOrbitalFourierRegularityProof`) proves
  `RegularOrbitalFourierRegularityStatement`, the local summability in Theorem 1.1 (printed
  p. 5): the Fourier transform of the orbital distribution of a regular element is given by a
  locally integrable function.

The Markdown pages of these five modules describe their proofs.
