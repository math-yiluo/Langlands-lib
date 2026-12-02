# σ-discrete series are σ-elliptic

The module `Langlands.BaseChange.SigmaDiscreteEllipticNonvanishing` proves
`SigmaDiscreteEllipticNonvanishingStatement` (module
`Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingStatement`) by the theorem
`sigmaDiscreteEllipticNonvanishing`, at all of its universe parameters `u v uW`: the field `F`,
the cyclic extension `E` and the representation space `W` vary independently.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero and `E` a field that is a cyclic
`F`-algebra of group `⟨σ⟩` of order `l`, with its module topology over `F`. Let `r : ℕ`, give
`GL_{r+1}(E)` its Borel σ-algebra, and let `τ` be an admissible representation of `GL_{r+1}(E)`
on a complex vector space that is a σ-discrete series representation
(`IsSigmaDiscreteSeries σ (r + 1) τ`). Then for every isomorphism `A` of `τ` onto `τ^σ` and
every Haar measure `μ` on `GL_{r+1}(E)`, some Schwartz–Bruhat function `φ` on `GL_{r+1}(E)` is
supported in the σ-elliptic set (`IsSigmaEllipticSupported σ l ⇑φ`) and satisfies
`tr(τ(φ) ∘ A) ≠ 0` (`twistedDistribution μ τ hτ A.toLinearMap φ ≠ 0`). The paired Markdown of
the statement module has the binders and notation in full.

This is the test-function form of Henniart–Lemaire 2011, II.5.14, Corollaire 2 (printed
p. 117), and of Arthur–Clozel 1989, Chapter 1, Lemma 2.12 (i) (printed p. 19).

## Proof

The theorem is `sigmaDiscreteEllipticNonvanishingReduction` (module
`Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction`) applied to two Library
theorems, at the same universe parameters `u v uW`:

- `sigmaDiscreteEllipticOrbitalTest : SigmaDiscreteEllipticOrbitalTestStatement.{u, v, uW}`
  (module `Langlands.BaseChange.SigmaDiscreteEllipticOrbitalTest`): in the setting above, some
  test function `φ₀` has σ-orbital integrals vanishing at every σ-regular element that is not
  σ-elliptic and satisfies `tr(τ(φ₀) ∘ A) ≠ 0` (Henniart–Lemaire 2011, II.5.13 and II.5.14,
  Proposition 2; Arthur–Clozel 1989, Chapter 1, Corollary 2.10 and Lemma 2.12 (ii)). That
  module obtains `φ₀` as a twisted pseudo-coefficient of `(τ, A)` from the twisted trace
  Paley–Wiener theorem. Its twisted trace at `(τ, A)` is `1`, and its twisted trace is zero for
  every σ-intertwiner of each irreducible admissible representation obtained by unnormalized
  smooth induction from an irreducible admissible σ-stable representation of a proper standard
  Levi subgroup. The theorem `properInducedVanishingOrbital` (module
  `Langlands.BaseChange.ProperInducedVanishingOrbital`) turns this spectral vanishing into the
  vanishing of the σ-orbital integrals.
- `twistedCharacterLocalIntegrability : TwistedCharacterLocalIntegrabilityStatement.{u, v, uW}`
  (module `Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof`): for an irreducible
  admissible `τ` and an isomorphism `A` of `τ` onto `τ^σ`, one function `Θ`, locally integrable
  for every Haar measure and locally constant near every σ-regular element, represents the
  twisted character `φ ↦ tr(τ(φ) ∘ A)` (Clozel 1987, Theorem 1; Arthur–Clozel 1989, Chapter 1,
  Proposition 2.2).

The reduction follows Arthur–Clozel's proof of Lemma 2.12 (i). If `Θ` is nonzero at a
σ-elliptic element `δ`, the indicator of a small compact open neighbourhood of `δ` inside the
open σ-elliptic set has twisted trace `Θ(δ)` times its measure, which is nonzero. Otherwise
`Θ` vanishes on the σ-elliptic set. Since `Θ` is invariant under σ-conjugation at σ-regular
elements, every σ-orbital integral of `φ₀ Θ` at a σ-regular element `δ` is `Θ(δ)` times that
of `φ₀`, hence zero. The comparison of integrals of concordant functions, applied to `φ₀ Θ` and
the zero function on `GL_{r+1}(F)`, then gives `tr(τ(φ₀) ∘ A) = ∫ φ₀ Θ dμ = 0`, a
contradiction. The Markdown of `Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction`
has the details.

## Sources

- G. Henniart, B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.5.13 (printed pp. 113–114) and II.5.14,
  Proposition 2 and Corollaire 2 (printed pp. 114–117).
- J. Arthur, L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Ann. of Math. Stud. 120 (1989), Chapter 1: Proposition 2.2 (printed pp. 11–12),
  Corollary 2.10 (printed p. 18), and Lemma 2.12 with its proof (printed p. 19).
- L. Clozel, *Characters of non-connected, reductive p-adic groups*, Canad. J. Math. 39 (1987),
  149–167, §3.3, Theorem 1.
