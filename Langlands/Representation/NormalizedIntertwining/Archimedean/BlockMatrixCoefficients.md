# Matrix coefficients of the archimedean blocks

This module states `BlockMatrixCoefficientStatement`, the conjunction of
`BlockMatrixCoefficientFor ℝ` and `BlockMatrixCoefficientFor ℂ`, and the auxiliary functional
`orbitFunctional`. It proves neither. The notation is that of the module `Basic` of
`Langlands/Representation/NormalizedIntertwining/Archimedean/`: a `Block F n` is a space of smooth
functions of moderate growth on `GL_n(F)`, stable under right translation and right derivatives;
its `K`-finite functions `b.KFinite`, `K = O(n)` or `U(n)` (`unitaryCompact F n`), carry the
`(𝔤, K)`-module `b.gkRep`, `b.gkLie`; and `Langlands.InvariantPositiveForm` (module
`Langlands.Representation.Unitary.Basic`) is a positive definite Hermitian form invariant under
`K`, conjugate-linear in its first argument.

## The statement

For a Haar measure `μK` on `K` and a finitely supported family `θ : GL_n(F) →₀ C(K, ℂ)`,
`orbitFunctional μK θ φ = ∑_y ∫_K θ_y(k) φ(y k) dμK(k)`, written `Λ_θ(φ)` below: an integral of
the function `φ` over the finitely many orbits `y K`, defined for every function `φ` (as a Bochner
integral; for continuous `φ` the integrands are continuous on the compact group `K`).

`BlockMatrixCoefficientFor F` quantifies over `n`, a block `b` whose `(𝔤, K)`-module is
irreducible and admissible (`b.IsIrreducibleAdmissible`), a form `h : InvariantPositiveForm
b.gkRep` with `h(dX v, w) + h(v, dX w) = 0` for every real direction `X ∈ 𝔤𝔩_n(F)` (the
hypotheses of `UnnormalizedAdjointStatement` on its forms), and a Haar measure `μK` on `K` (Borel
σ-algebra). It asserts:

- (i) for every `K`-finite `u` some `θ` represents `h(u, ·)`: `h(u, v) = Λ_θ(v)` for every
  `K`-finite `v`;
- for all `K`-finite `u`, `v`, every `θ_u` representing `h(u, ·)` and `θ_v` representing
  `h(v, ·)` in the sense of (i), and every `x ∈ GL_n(F)`, with `(R(x) φ)(y) = φ(y x)`:
  - (ii) `Λ_{θ_u}(R(x) v) = conj Λ_{θ_v}(R(x⁻¹) u)`;
  - (iii) `|Λ_{θ_u}(R(x) v)| ≤ √(Re h(u, u)) √(Re h(v, v))`.

Conditions (ii) and (iii) concern every representing family, not a chosen one. In particular
`Λ_{θ_u}(R(x) v)` does not depend on the choice of `θ_u` representing `h(u, ·)`, since the right
side of (ii) does not involve it. Applying (ii) twice gives, for `k ∈ K`,
`Λ_{θ_u}(R(k x) v) = Λ_{θ_{u'}}(R(x) v)` with `u' = R(k⁻¹) u` and `θ_{u'}` representing
`h(u', ·)`: the coefficients are invariant under `K`.

## Mathematical content

The proposition says that the values `Λ_{θ_u}(R(x) v)` are the matrix coefficients
`⟨e u, Π(x) e v⟩` of a unitary representation `Π` of `GL_n(F)` whose Harish-Chandra module is
identified with `(b.KFinite, h)` by an isometric `(𝔤, K)`-isomorphism `e`. (ii) is then the
unitarity of `Π`, `⟨e u, Π(x) e v⟩ = conj ⟨e v, Π(x⁻¹) e u⟩`, and (iii) is the Cauchy–Schwarz
inequality. It follows from three facts.

1. *Orbit integrals (i).* Admissibility alone gives (i). Let `τ` run over the finitely many
   `K`-types of `u`, and let `E_τ` be the `K`-isotypic projection, `E_τ φ = d_τ ∫_K conj χ_τ(k)
   R(k) φ dk`. On `K`-finite functions `E_τ` is the algebraic projection, and `h(u, v) =
   ∑_τ h(u_τ, E_τ v)` by the `K`-invariance of `h`. Each `E_τ b.KFinite` is
   finite-dimensional, so the linear form `h(u_τ, ·)` on it is a combination
   `∑_j a_j φ(y_j)` of point evaluations, and `h(u, v) = ∑_τ ∑_j a_j d_τ ∫_K conj χ_τ(k)
   v(y_j k) dk`, an orbit integral.
2. *Unitary globalization.* By Harish-Chandra's theorem an admissible, finitely generated
   (here irreducible) `(𝔤, K)`-module with a positive definite invariant Hermitian form is the
   Harish-Chandra module of a unitary representation, isometrically (Wallach 1988, Theorem
   6.A.4.2, printed pp. 221–224, for connected groups, and Theorem 3.4.11, printed pp. 85–86,
   for the uniqueness; Harish-Chandra 1953, Theorems 8 and 9, printed pp. 231 and 233).
3. *Determination of coefficients.* For `K`-finite `u`, `v`, both `x ↦ Λ_{θ_u}(R(x) v)` and
   `x ↦ ⟨e u, Π(x) e v⟩` are real analytic. The first is a continuous functional applied to the
   right translates of `v`, a `K`-finite function on which the centre of the enveloping algebra
   acts finitely, and the second is a coefficient of the analytic vector `e v`; both are
   analytic by the argument of Wallach 1988, 3.4.9, printed p. 85. For functions on the
   archimedean `GL_n` of a number field, the Library's
   `Langlands.Global.ArchimedeanGL.jointFiniteAnalyticity` (module
   `Langlands.Global.ArchimedeanJointFiniteAnalyticityProof`) is this analyticity. At a point
   `k ∈ K` the derivatives of the two functions along `D ∈ U(𝔤)` are `h(R(k⁻¹) u, D v)` and
   `⟨e R(k⁻¹) u, e D v⟩`, which are equal. So the two functions agree on each component
   `k G⁰`, and `GL_n(F) = K · GL_n(F)⁰`.

No continuity of the realization `b.KFinite → C(GL_n(F))` with respect to the unitary norm is
used: (i) involves only `K`-finite functions, and (3) only point values of right translates. The
extension theorem `Langlands.Archimedean.realSmoothCasselmanWallachExtension` is not needed
(and covers only `GL_n(ℝ)` and Banach carriers).

## Use

The proposition is the input that the archimedean `UnnormalizedAdjointStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointInputs`) needs beyond the
integration theory of `GL_N(F)`. There the forms are given only on `K`-finite functions, while the
intertwining integral `(A f)(k)` is a pointwise integral of the values of `f` at
`w_σ⁻¹ n(x) k`, which are Levi translates of `K`-finite vectors. Orbit integrals extend `h(u, ·)`
to these translates. Exchanging them with the integral over `n(x)` involves only right
`K`-translates of `f`, whose span is finite-dimensional because `f` is `K`-finite. (ii) makes the
pairing of the two translated values a well-defined function on `GL_N(F)`, and (iii) bounds it
independently of `f`. A kernel integrated over a neighbourhood in `GL_n(F)` would instead need
bounds on `|f|` that are locally uniform in `GL_N(F)`. A growth exponent of the realizing
functions depends on the function, while the constant of the cone of convergence in
`UnnormalizedAdjointStatement` may not depend on `f`.

## Sources

- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988 (PDF page = printed page + 20):
  3.4.9, printed p. 85 (analyticity of `K`-finite vectors on which the Casimir operator acts
  finitely); Theorem 3.4.11, printed pp. 85–86 (infinitesimally equivalent unitary
  representations are unitarily equivalent, through `G = K G⁰`); Lemma 6.A.4.1 and Theorem
  6.A.4.2, printed pp. 220–224 (Harish-Chandra's theorem: an admissible finitely generated
  `(𝔤, K)`-module with an invariant inner product is the `K`-finite part of a unitary
  representation, for connected `G`).
- Harish-Chandra, *Representations of a semisimple Lie group on a Banach space I*, Trans. Amer.
  Math. Soc. 75 (1953), 185–243 (PDF page = printed page − 184): Theorem 8, printed p. 231
  (infinitesimal and unitary equivalence of irreducible unitary representations), Theorem 9,
  printed p. 233 (an infinitesimally unitary quasi-simple irreducible Banach representation is
  infinitesimally equivalent to a unitary one).
- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
  §I.1 (4), printed p. 607: the adjoint property of the intertwining operators that the consumer
  `UnnormalizedAdjointStatement` formalizes for the unnormalized integrals.
