# Local boundedness and continuity of elliptic orbital integrals of Schwartz functions on GL_n

Lean module: `Langlands.BaseChange.EllipticSchwartzOrbitalContinuity`, namespace
`Langlands.BaseChange`.

The theorem `ellipticSchwartzOrbitalContinuity` proves
`EllipticSchwartzOrbitalContinuityStatement.{u}` of the module
`Langlands.BaseChange.EllipticSchwartzOrbitalContinuityStatement`.

## The proposition

Let `F` be a nonarchimedean local field of characteristic zero, `0 < n`, `G = GL_n(F)` with
center `Z`, and `μ` a Haar measure on `G ⧸ Z`. Let `f` be in the Harish-Chandra Schwartz space of
`G` (`HarishChandraSchwartz.schwartzSubmodule`, described by the weight
`Ξ = minorSphericalWeight F n` and the height `σ = matrixHeight F n`), and let `γ` be regular
elliptic. For `x ∈ G` let `o x` be the function `gZ ↦ f(g x g⁻¹)` on `G ⧸ Z`. The proposition
says that on some open neighbourhood `U` of `γ` every `o x` is `μ`-integrable, the integrals
`∫ |o x| dμ` are bounded uniformly in `x ∈ U`, and `x ↦ ∫ o x dμ` is continuous at `γ`. This is
Harish-Chandra's convergence of orbital integrals on the Schwartz space (Laurent Clozel,
*Invariant harmonic analysis on the Schwartz space of a reductive p-adic group*, Progr.
Math. 101, 1991, §2, Theorem 2 and Proposition 2, printed pp. 103–105) at a regular elliptic
element of `GL_n(F)`.

## Proof

The proof composes four theorems of the Library. Each is stated for every universe `u`.

1. `ellipticHeckeOrbitalLocalConstancy` (module
   `Langlands.BaseChange.EllipticHeckeOrbitalLocalConstancyProof`) proves
   `EllipticHeckeOrbitalLocalConstancyStatement`. For a compact open subgroup `K` and a regular
   elliptic `γ`, the orbital integrals of all compactly supported `K`-bi-invariant functions are
   constant on one open neighbourhood of `γ`.
2. `ellipticSchwartzOrbitalNearbyFiniteness` (module
   `Langlands.BaseChange.EllipticSchwartzOrbitalNearbyFinitenessProof`) proves
   `EllipticSchwartzOrbitalNearbyFinitenessStatement`. There is a real `r` such that every open
   neighbourhood of `γ` contains a point `x` where the lower integral of
   `gZ ↦ Ξ(g x g⁻¹) (1 + σ(g x g⁻¹))^(-r)` against `μ` is finite. The conjugation is taken by the
   representative `q.out` of each coset `q`.
3. `ellipticSchwartzOrbitalUniformBoundReduction` (module
   `Langlands.BaseChange.EllipticSchwartzOrbitalUniformBoundReduction`) proves that the
   propositions of items 1 and 2 together imply `EllipticSchwartzOrbitalUniformBoundStatement`:
   the orbital integrals of the majorant `Ξ (1 + σ)^(-r)` are bounded uniformly on a
   neighbourhood of `γ`, a form of Clozel's Corollary 2 (printed p. 106) at a regular elliptic
   point. The majorant is cut off to `σ ≤ R`. The cut-offs are compactly
   supported and bi-invariant under a compact open subgroup of integral matrices, so item 1 makes
   their orbital integrals constant near `γ`. Monotone convergence carries this to the majorant,
   and the finite value at the nearby point of item 2 bounds them all.
4. `ellipticSchwartzOrbitalContinuityReduction` (module
   `Langlands.BaseChange.EllipticSchwartzOrbitalContinuityReduction`) proves that
   `EllipticSchwartzOrbitalUniformBoundStatement` implies
   `EllipticSchwartzOrbitalContinuityStatement`. The Schwartz estimate
   `|f| ≤ ν_r(f) Ξ (1 + σ)^(-r)` gives integrability and the uniform bound. For continuity at
   `γ`, `f` is cut off to `σ ≤ R`. The tail is bounded uniformly through `ν_(r+1)(f)`, and the
   compactly supported part is handled by the compactness lemma `exists_isCompact_conj_entry_le`
   and dominated convergence.

The Lean proof is the term
`ellipticSchwartzOrbitalContinuityReduction (ellipticSchwartzOrbitalUniformBoundReduction ellipticHeckeOrbitalLocalConstancy ellipticSchwartzOrbitalNearbyFiniteness)`.
The Markdown pages of these four modules give the arguments in detail and their sources: Clozel
1991, §2, and A. J. Silberger, *Introduction to harmonic analysis on reductive p-adic groups*,
Princeton University Press, 1979, §§4.7–4.8.
