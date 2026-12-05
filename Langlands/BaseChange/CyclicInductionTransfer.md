# Transfer factors, `κ`-orbital integrals and matching for cyclic automorphic induction

Module `Langlands.BaseChange.CyclicInductionTransfer`, namespace `Langlands.BaseChange`.
Write `GL_n(R)` for the Library's `GeneralLinear n R` (Mathlib's
`Matrix.GeneralLinearGroup (Fin n) R`) and `det` for `GeneralLinear.determinant`.

## Source

G. Henniart and R. Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`
(abbreviated HH below; PDF page = printed page − 130):

- 3.1, printed p. 139: the cyclic extension `E/F` of degree `d` and the character `κ` of `F^×`
  attached to it, the identification `E^m = F^{md}` and the embedding of `H = GL(m, E)` in
  `G = GL(n, F)`, `n = md`; `κ(det h) = 1` on `H`, since `det_G(h) = N_{E/F}(det_H(h))`;
- 3.2, printed pp. 139–140: `D_G`, `D_H`, the regular sets `G'`, `H'`, the inclusion
  `H ∩ G' ⊂ H'`, the factor `Δ^{H,1}_G`, the resultant `r(γ, δ)`, the product `Δ̃(γ)`, and
  the Lemma on the constant `e₀`;
- 3.3, printed p. 140: `Δ^{H,2}_G(γ) = κ(e₀ Δ̃(γ))` and `Δ^H_G = Δ^{H,1}_G Δ^{H,2}_G`;
- 3.4, printed p. 140: the orbital integral `Λ^H(f, γ)` and the `κ`-orbital integral
  `Λ^G_κ(φ, γ)`;
- 3.5, printed pp. 140–141: the normalization of the measures;
- 3.6, printed p. 141: the Definition of matching orbital integrals and its Remarks 1 and 2;
- 3.8, printed p. 142: the necessary condition on `f` that precedes the Theorem.

## Setting

`F` and `E` are fields, `E` an `F`-algebra, `d m : ℕ`. A basis `b : Module.Basis (Fin d) F E`
plays the role of HH's `F`-linear isomorphism `E ≅ F^d`; `σ₀ : E ≃ₐ[F] E` is HH's generator of
`Gal(E/F)`; `κ : Fˣ →* Circle` is a unitary character of `F^×`; `e₀ : E` is HH's constant of
Lemma 3.2. The definitions put no hypothesis on `E/F` beyond what each one needs (for
`inductionTransferFactorOne`, `F` is a nonarchimedean local field). The statement module
`Langlands.BaseChange.CyclicInductionRegularTransferStatement` adds HH's hypotheses: `E/F`
cyclic of degree `d` with generator `σ₀`, `κ` with kernel the norm group of `E`, `e₀ ≠ 0` with
`σ₀ e₀ = (−1)^{m(d−1)} e₀`.

Centralizers, orbital integrals, compatible quotient measures and the measurable structure on
the coset spaces are those of `Langlands.BaseChange.OrbitalIntegral` (`glCentralizer`,
`orbitalIntegral`, `QuotientIntegration.IsCompatible`, `QuotientIntegration.LeftQuotient`, and
the local instances `leftQuotientMeasurableSpace` (high priority) and `leftQuotient_borelSpace`,
which this module installs again).

## Definitions

1. **The embedding** (HH 3.1). `restrictionMatrixAlgHom b m :
   Matrix (Fin m) (Fin m) E →ₐ[F] Matrix (Fin (m * d)) (Fin (m * d)) F` replaces each entry
   `A i j` by the `d × d` matrix `Algebra.leftMulMatrix b (A i j)` of multiplication by `A i j`
   in the basis `b` (`AlgHom.mapMatrix`), reads the resulting matrix of blocks as a matrix
   indexed by `Fin m × Fin d` (`Matrix.compAlgEquiv`), and reindexes along
   `finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d)` (`Matrix.reindexAlgEquiv`). It is the
   matrix, in the `F`-basis of `E^m` formed by `b` in each coordinate, of the `F`-linear map of
   `E^m` defined by an `E`-matrix. `restrictionEmbedding b m : GL_m(E) →* GL_{md}(F)` is its
   map on units (`Units.map`). This is HH's embedding `H ⊂ G` for the identification
   `E^m = F^{md}` given by `b`. The lemma `restrictionEmbedding_val` (proof: `rfl`) states
   that the underlying matrix of `restrictionEmbedding b m h` is
   `restrictionMatrixAlgHom b m h`.
2. **Resultants** (HH 3.2). `charpolyResultant γ δ`, for `γ δ : GL_m(E)`, is
   `Polynomial.resultant` of the characteristic polynomials of `γ` and `δ`. Both are monic of
   degree `m`, so it equals `∏_{i,j=1}^m (c_i − d_j)` for the eigenvalues `c_i` of `γ` and
   `d_j` of `δ` in a splitting field (Mathlib's `Polynomial.resultant_eq_prod_roots_sub`):
   HH's `r(γ, δ)`. `cyclicResultantProduct σ₀ d γ` is
   `∏_{i : Fin d} ∏_{j ∈ Finset.Ioi i} r(σ₀^i γ, σ₀^j γ)`, where `σ₀^i` acts entrywise
   (`entrywiseAut (σ₀ ^ i) m`, module `Langlands.BaseChange.Norm`): HH's
   `Δ̃(γ) = ∏_{0 ≤ i < j ≤ d−1} r(σ₀^i γ, σ₀^j γ)`.
3. **First transfer factor** (HH 3.2). For a nonarchimedean local field `F`,
   `inductionTransferFactorOne b γ` is the real number
   `√|D_G(γ)|_F / √|N_{E/F}(D_H(γ))|_F`, where `D_G(γ)` is `weylDiscriminant` of
   `restrictionEmbedding b m γ` in `GL_{md}(F)`, `D_H(γ)` is `weylDiscriminant γ` in `GL_m(E)`
   (module `Langlands.BaseChange.WeylIntegrationData`), `N_{E/F}` is `Algebra.norm F`, and
   `|·|_F` is `LocalField.residueNormalizedAbsoluteValue F`, the normalized absolute value of
   `F` (module `Langlands.LocalField.ResidueNormalization`). It is HH's
   `Δ^{H,1}_G(γ) = |D_G(γ)|_F^{1/2} |D_H(γ)|_E^{−1/2}`; see the explanations below for `D` and
   for `|x|_E = |N_{E/F}(x)|_F`.
4. **Second transfer factor** (HH 3.3). `inductionTransferFactorTwo κ σ₀ d e₀ γ` is `κ(a)`
   (as a complex number) when some `a ∈ F^×` has image `e₀ Δ̃(γ)` in `E`, and `0` otherwise.
   The element `a` is unique because `algebraMap F E` is injective, so the value does not
   depend on the choice made by `Exists.choose`. It is HH's `Δ^{H,2}_G(γ) = κ(e₀ Δ̃(γ))`
   wherever HH define it (see below).
5. **Transfer factor** (HH 3.3). `inductionTransferFactor b κ σ₀ e₀ γ` is the complex product
   `Δ^{H,1}_G(γ) Δ^{H,2}_G(γ)`: HH's `Δ^H_G(γ)`.
6. **`κ`-orbital integral** (HH 3.4). For `γ : GL_n(F)`, a measure `ν` on
   `LeftQuotient (glCentralizer γ)` and `φ : GL_n(F) → ℂ`, `kappaOrbitalIntegral κ γ ν φ` is
   `weightedOrbitalIntegral (κ ∘ det) γ h ν φ` of
   `Langlands.TraceFormula.AbstractSimpleWeightedStatement`, that is
   `∫_{G_γ \ G} φ(g⁻¹ γ g) κ(det g) dν(g)`, when `h` proves that `κ ∘ det` is trivial on the
   centralizer `G_γ`, and `0` otherwise. This is HH's `Λ^G_κ(φ, γ)`, defined by the same
   integral when `κ(g) = 1` for all `g ∈ G_γ` and set to `0` otherwise. Left translation by
   `c ∈ G_γ` multiplies the integrand by `κ(det c)`, so the integrand descends to `G_γ \ G` for
   every `φ` exactly in the first case, which is why `weightedOrbitalIntegral` takes the
   triviality proof as an argument. It is a Mathlib
   Bochner integral, `0` for a non-integrable integrand; no convergence is asserted.
7. **Matching at one element** (HH 3.6). `KappaMatchAt b κ σ₀ e₀ μG μH φ f γ`, for measures
   `μG` on `GL_{md}(F)` and `μH` on `GL_m(E)`, `φ : GL_{md}(F) → ℂ`, `f : GL_m(E) → ℂ` and
   `γ : GL_m(E)`, says: for all right Haar measures `μTH` on `glCentralizer γ` and `μTG` on
   `glCentralizer (restrictionEmbedding b m γ)` whose images in `GL_{md}(F)` (under
   `t ↦ restrictionEmbedding b m t` and under the inclusion, both `Measure.map`) are equal,
   and all `νH`, `νG` with `IsCompatible (glCentralizer γ) μH μTH νH` and
   `IsCompatible (glCentralizer (restrictionEmbedding b m γ)) μG μTG νG`,
   `Δ^H_G(γ) Λ^G_κ(φ, γ) = Λ^H(f, γ)`, where `Λ^G_κ(φ, γ)` is `kappaOrbitalIntegral` at the
   image of `γ` with `νG` and `Λ^H(f, γ)` is `orbitalIntegral γ νH f`.
8. **Matching** (HH 3.6, Definition). `AreKappaMatching b κ σ₀ e₀ μG μH φ f`: `KappaMatchAt`
   holds at every `γ : GL_m(E)` with `IsRegularSemisimple (restrictionEmbedding b m γ)`, that
   is, at every `γ ∈ H ∩ G'`. This is HH's "`φ` and `f` have matching orbital integrals":
   `Δ^H_G(γ) Λ^G_κ(φ, γ) = Λ^H(f, γ)` for all `γ ∈ H ∩ G'`.
9. **The condition of HH 3.8 (ii).** `IsKappaTransferCompatible b κ σ₀ e₀ μH f`: for every
   `x : GL_{md}(F)` and all `γ γ' : GL_m(E)` such that the image of `γ` is regular semisimple
   and the image of `γ'` is `x⁻¹ (image of γ) x`, for all right Haar measures `μT` on
   `glCentralizer γ` and `μT'` on `glCentralizer γ'` such that the image of `μT'` in
   `GL_{md}(F)` equals the image of `μT` under `t ↦ x⁻¹ (image of t) x`, and all quotient
   measures `ν`, `ν'` compatible with `μH / μT` and `μH / μT'`,
   `Λ^H(f, γ') = Δ^H_G(γ') Δ^H_G(γ)⁻¹ κ(det x)⁻¹ Λ^H(f, γ)`
   (`orbitalIntegral γ' ν' f` on the left, `orbitalIntegral γ ν f` on the right; `⁻¹` is the
   inverse in `ℂ`). This is HH's condition
   `Λ^H(f, x⁻¹γx) = Δ^H_G(x⁻¹γx) Δ^H_G(γ)^{−1} κ(x)^{−1} Λ^H(f, γ)` for all `x ∈ G` and
   `γ ∈ H ∩ G'` with `x⁻¹γx ∈ H` (printed p. 142).

No measure is chosen or normalized inside a definition, and no definition uses an axiom or an
unproved assertion.

## Mathematical explanations (not formalized)

**Discriminants and regular elements.** HH write `det(t − 1 + Ad(x)) = D_G(x) t^n + (higher
terms)` (following Harish-Chandra). For `x ∈ GL_n`, `det(t − 1 + Ad x)` is
`(−1)^{n²} P(−t)`, where `P(X) = det(X − (Ad x − 1))` is the characteristic polynomial of
`Ad x − 1` on the `n²`-dimensional space of matrices; its coefficient of `t^n` is
`(−1)^{n² + n}` times the coefficient of `X^n` in `P`, and `n² + n` is even. So `D_G(x)` is
`weylDiscriminant x`, the coefficient of `X^n` in `P` (`linearAdjoint x` is `a ↦ x a x⁻¹`).
The same holds for `D_H` over `E` with `m` in place of `n`. HH's `G'` is `{x : D_G(x) ≠ 0}`,
the elements with `n` distinct eigenvalues in an algebraic closure (HH 3.2); a polynomial is
separable exactly when it has distinct roots in an algebraic closure, so `G'` is the set of
`x` with `IsRegularSemisimple x` (separable characteristic polynomial,
`Langlands.JacquetLanglands.IsRegularSemisimple`), in every characteristic.

**The absolute value of `E`.** For a finite extension `E` of a nonarchimedean local field `F`
with residue degree `f`, the normalized absolute value of `E` is `|x|_E = |N_{E/F}(x)|_F`:
both are multiplicative, both are `1` on units (the norm of a unit of `E` is a unit of `F`),
and for a uniformizer `ϖ_E`, `N_{E/F}(ϖ_E)` has valuation `f` in `F`, so
`|N_{E/F}(ϖ_E)|_F = q_F^{−f} = q_E^{−1} = |ϖ_E|_E`. Definition 3 uses the right-hand side,
which needs no local-field structure on `E`. `Algebra.norm F` is the field norm when `E` is
finite-dimensional over `F` (the statement module assumes `[FiniteDimensional F E]`); it is `1`
otherwise.

**Where the factors are HH's.** HH define `Δ^{H,1}_G` on `H'` and `Δ^H_G` on `H ∩ G'`. Off
`H'`, Definition 3 divides by `√0` and takes Lean's value `0`; on `H'` it is HH's value.
Since `H ∩ G' ⊂ H'` (HH 3.2), Definition 3 is HH's factor at every element where matching is
tested. For Definition 4: if `γ ∈ H ∩ G'`, the eigenvalues of the image of `γ` in `G` are the
`σ₀^i`-conjugates of those of `γ`, pairwise distinct, so `Δ̃(γ) ≠ 0`; and
`σ₀(Δ̃(γ)) = (−1)^{m(d−1)} Δ̃(γ)` (HH, proof of Lemma 3.2, from
`r(δ, γ) = (−1)^m r(γ, δ)`). If `e₀ ≠ 0` and `σ₀ e₀ = (−1)^{m(d−1)} e₀`, then `e₀ Δ̃(γ)` is a
nonzero element of `E` fixed by `σ₀`, hence the image of a unique `a ∈ F^×` when the fixed
field of `σ₀` is `F`, and Definition 4 is `κ(a) = κ(e₀ Δ̃(γ))`. The `0` branch is never used
at `γ ∈ H ∩ G'` under these hypotheses. As HH note (3.3, 3.7), `Δ^{H,2}_G` depends on `e₀` and
`σ₀`: changing `e₀` multiplies it by a constant, and changing `σ₀` changes the signs of the
factors of `Δ̃` independently of `γ`.

**The `κ`-orbital integral on `H ∩ G'`.** By HH 3.1, `det_G(h) = N_{E/F}(det_H(h))` for
`h ∈ H`, so `κ ∘ det` is trivial on the image of `H` when `κ` is trivial on norms. For
`γ ∈ H ∩ G'`, the centralizer of the image of `γ` in `G` is the image of the centralizer `H_γ`
(HH 3.4): it is commutative, contains the image of `H_γ` and has the same dimension. So the
first branch of Definition 6 is taken at all `γ` where matching is tested. Neither fact is
proved in this module.

**Measures.** HH normalize (3.5) the Haar measure of `G` (resp. `H`) by giving `GL(n, R_F)`
(resp. `GL(m, R_E)`) measure one, and the measure `dt` on `T = G_γ = H_γ`, a product of
groups `GL(1, L)`, by giving each `GL(1, R_L)` measure one; they compare `dg/dt` and `dh/dt`.
Definition 7 takes `μG` and `μH` as parameters and quantifies over the centralizer measures,
requiring the same measure on the common centralizer, as HH's Remark 1 to 3.6 allows: replacing
the common `dt` by `c dt` (`c > 0`) multiplies both compatible quotient measures by `c⁻¹`, hence
both sides of the matching identity. HH's measure on `T` is a right Haar measure, and the
compatible quotient measures are `dg/dt` and `dh/dt` by Weil's formula (the conditions of
`IsCompatible`), so HH's identity at `γ` is one instance of Definition 7; conversely every
instance is a positive multiple of HH's. The images in Definition 7 use `Measure.map`, which is
`0` along a map that is not almost-everywhere measurable. The inclusion of a subgroup is
continuous, and `restrictionEmbedding b m` is continuous when `E` carries the `F`-module
topology (`[IsModuleTopology F E]`, assumed in the statement module), since its matrix entries
are `F`-linear functions of the entries of `h`; this continuity is not proved here. When the
image of `γ` is regular, `restrictionEmbedding b m` restricts to a bijection of `H_γ` onto
`G_{γ}`, so for every right Haar measure `μTH` there is a `μTG` with the same image; the
quantifier in Definition 7 is therefore not vacuous once the measures exist.

**Definition 9 is necessary for matching.** HH's Remark 2 to 3.6: the substitution
`g ↦ x g` gives `Λ^G_κ(φ, x⁻¹ γ x) = κ(x)^{−1} Λ^G_κ(φ, γ)`, with the measure on
`G_{x⁻¹γx} = x⁻¹ G_γ x` transported from that on `G_γ`. If `φ` and `f` match, then for
`γ, γ' = x⁻¹γx ∈ H ∩ G'`,
`Λ^H(f, γ') = Δ^H_G(γ') Λ^G_κ(φ, γ') = Δ^H_G(γ') κ(x)^{−1} Λ^G_κ(φ, γ) =
Δ^H_G(γ') Δ^H_G(γ)^{−1} κ(x)^{−1} Λ^H(f, γ)`. In Definition 9 the transport is the measure
condition on `μT` and `μT'`. HH's normalized measures on `T` and `x⁻¹ T x` correspond under
conjugation (each factor `GL(1, L)` goes to an isomorphic factor, units to units), and scaling
`μT` by `c` scales `μT'` by `c` and both sides by `c⁻¹`, so Definition 9 is HH's condition.
The image of `γ` in `G` is regular, hence so is the image of `γ'`, and `Δ^H_G(γ) ≠ 0` at such
`γ` under the hypotheses of the statement module; Definition 9 does not need this.

**Choice of the embedding.** Another basis `b'` of `E` gives an embedding conjugate to the one
of `b` by an element `x` of `G` (block diagonal, with blocks the change-of-basis matrix).
`Δ^H_G` does not depend on `b` (`D_G` is invariant under conjugation and `Δ̃` is computed in
`H`), and by HH's Remark 2 the `κ`-orbital integrals change by the constant `κ(det x)^{−1}`.
HH (3.7) use this to see that `κ`-lifting does not depend on the embedding; the definitions
here keep `b` as a parameter.

## Dependencies

`Langlands.BaseChange.OrbitalIntegral` (`glCentralizer`, the local measurable-space
instances); `Langlands.TraceFormula.TwistedOrbital` (`orbitalIntegral`), through it;
`Langlands.BaseChange.Norm` (`entrywiseAut`), through it;
`Langlands.BaseChange.WeylIntegrationData` (`weylDiscriminant`);
`Langlands.TraceFormula.AbstractSimpleWeightedStatement` (`weightedOrbitalIntegral`);
`Langlands.LocalField.ResidueNormalization` (`LocalField.residueNormalizedAbsoluteValue`);
`Langlands.JacquetLanglands.IsRegularSemisimple`; `Langlands.QuotientIntegration.IsCompatible`
and `LeftQuotient`; Mathlib's `Matrix.compAlgEquiv`, `Matrix.reindexAlgEquiv`,
`Algebra.leftMulMatrix`, `Algebra.norm` and `Polynomial.resultant`.

`restrictionEmbedding_finProd` identifies each matrix entry of the restriction of scalars with the corresponding entry of the left multiplication matrix in the chosen basis.
