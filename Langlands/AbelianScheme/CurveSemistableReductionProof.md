# The semistable reduction theorem for curves

Module `Langlands.AbelianScheme.CurveSemistableReductionProof`, namespace
`Langlands.AbelianScheme`. The theorem `curveSemistableReduction` proves
`Langlands.AbelianScheme.CurveSemistableReductionStatement` (module
`Langlands.AbelianScheme.CurveSemistableReductionStatement`) in every
universe `u`: a smooth proper geometrically connected curve `c : C ⟶ Spec L`
over the fraction field `L` of a discrete valuation ring `W` has a finite
separable extension `L'` of `L` such that, over every discrete valuation ring
`W'` with fraction field `L'` and a local homomorphism `W → W'` compatible
with `L → L'`, the curve `C ×_L L'` is the generic fibre of a scheme over
`W'` with `IsSemistableCurve` and `HasNormalStalks`. The exact quantifiers
are those of the statement module.

The proof combines two theorems of the Library:

- `Langlands.AbelianScheme.CurvePicardTorsionExtension.curvePicardTorsionExtension`
  (module `Langlands.AbelianScheme.CurvePicardTorsionExtensionProof`), which
  proves `Langlands.AbelianScheme.CurvePicardTorsionExtensionStatement`: a
  smooth proper geometrically connected curve over a field `K` acquires a
  rational point and an injective homomorphism `(ℤ/nℤ)^{2g} → Pic` over a
  finite separable extension of `K`, for every `n` nonzero in `K`;
- `Langlands.AbelianScheme.curveSemistableReductionOfPicardTorsion` (module
  `Langlands.AbelianScheme.CurveSemistableReductionOfPicardTorsionProof`),
  which proves
  `Langlands.AbelianScheme.CurveSemistableReductionOfPicardTorsionStatement`:
  over a discrete valuation ring `R` with fraction field `K` and residue
  field `k`, a smooth proper geometrically connected curve of genus `g` over
  `K` with a rational point and an injective homomorphism
  `(ℤ/ℓℤ)^{2g} → Pic(C)`, for a prime `ℓ > 768 g` nonzero in `k`, is the
  generic fibre of a normal semistable curve over `R`.

The step from these two to the theorem is the reduction of the Stacks
Project, chapter *Semistable Reduction* (tag 0C2P), version ed88ff78,
registered as `stacks-project-ed88ff78-semistable-reduction`: Theorem 18.1
(tag 0CDN, printed p. 58) and the reduction paragraphs at the beginning of
Sections 15, 16 and 17 (tags 0CDK, 0CEG, 0CEI, printed pp. 54, 55 and 57).

## Declarations

- `IsSmoothProperCurve.pullback_snd_algebraMap hc`: if `c : C ⟶ Spec K` satisfies
  `IsSmoothProperCurve c` and `K → K'` is a field extension, then the second
  projection `pullback.snd c (Spec.algebraMap K K')` satisfies
  `IsSmoothProperCurve`. Each of the three conditions (smooth of relative
  dimension one, proper, geometrically connected) is stable under base change,
  and Lean finds the corresponding instances for the pullback.
- `exists_prime_lt_natCast_ne_zero k N`: for a field `k` and a natural number
  `N` there is a prime `ℓ > N` with `(ℓ : k) ≠ 0`. Take a prime
  `ℓ ≥ N + char k + 1` (`Nat.exists_infinite_primes`). If `ℓ = 0` in `k`, the
  characteristic `char k` divides `ℓ` (`ringChar.spec`), so `char k` is `1`
  or `ℓ`. The characteristic of a field is not `1` (`CharP.ringChar_ne_one`),
  and `char k = ℓ` contradicts `ℓ > char k`.
- `curveSemistableReduction_of_picardTorsion hE hM`: the implication

  ```text
  CurvePicardTorsionExtensionStatement.{u} →
    CurveSemistableReductionOfPicardTorsionStatement.{u} →
      CurveSemistableReductionStatement.{u}
  ```
- `curveSemistableReduction_of_semistableReductionOfPicardTorsion hM`: the
  implication
  `CurveSemistableReductionOfPicardTorsionStatement.{u} → CurveSemistableReductionStatement.{u}`,
  obtained from the previous one by supplying the first premise with the
  theorem `Langlands.AbelianScheme.CurvePicardTorsionExtension.curvePicardTorsionExtension`
  (module `Langlands.AbelianScheme.CurvePicardTorsionExtensionProof`), which
  proves `CurvePicardTorsionExtensionStatement`.
- `curveSemistableReduction`: the theorem
  `CurveSemistableReductionStatement.{u}`, obtained from the previous
  implication by supplying its premise with
  `Langlands.AbelianScheme.curveSemistableReductionOfPicardTorsion`.

## Proof of the implication

Let `W` be a discrete valuation ring with fraction field `L`, residue field
`k = IsLocalRing.ResidueField W`, and `c : C ⟶ Spec L` with
`IsSmoothProperCurve c`, of genus `g = c.genus`.

1. Choose a prime `ℓ > 768 g` with `(ℓ : k) ≠ 0`
   (`exists_prime_lt_natCast_ne_zero`). Then `(ℓ : W) ≠ 0`, because the
   residue map `W → k` sends `ℓ` to `ℓ`, and `(ℓ : L) ≠ 0`, because
   `W → L` is injective (`IsFractionRing.injective`).
2. Apply `CurvePicardTorsionExtensionStatement` with `n = ℓ`. It gives a
   finite separable extension `L'` of `L`, a section of
   `C_{L'} = pullback c (Spec.algebraMap L L') ⟶ Spec L'` and an injective
   homomorphism `φ : (ℤ/ℓℤ)^{2g} → Pic(C_{L'})`. The field `L'` is the one
   required by `CurveSemistableReductionStatement`.
3. Let `W'` be a discrete valuation ring with fraction field `L'` and a local
   homomorphism `W → W'`, as in the statement. The curve `C_{L'}` over `L'` is
   a smooth proper geometrically connected curve
   (`IsSmoothProperCurve.pullback_snd_algebraMap`), of the same genus `g`
   (`AlgebraicGeometry.Scheme.Hom.genus_baseChangeField` of the
   weil-conjectures package: the dimension of the global differential forms
   does not change under field extension). Since `W → W'` is local, it
   induces a homomorphism of residue fields `k → k'`
   (`IsLocalRing.ResidueField.map`), which is injective as a homomorphism of
   fields, so `(ℓ : k') ≠ 0`.
4. Apply `CurveSemistableReductionOfPicardTorsionStatement` to `W'`, `L'`, the
   curve `C_{L'}`, the prime `ℓ`, the section from step 2 and the homomorphism
   `φ` (its source `(ℤ/ℓℤ)^{2 g}` is rewritten along the equality of genera
   from step 3). It gives a scheme `X`, a semistable curve `x : X ⟶ Spec W'`
   with normal stalks and `i : C_{L'} ⟶ X` such that the square over
   `Spec L' ⟶ Spec W'` is a pullback, which is the conclusion of
   `CurveSemistableReductionStatement` for `W'`.

The field `L'` from step 2 depends only on `W`, `L`, `C` and `ℓ`, not on
`W'`: the same extension works for every localization of the integral
closure of `W` in `L'`, as the statement requires. In the Stacks Project the
corresponding step chooses `ℓ` and the extension before localizing the
integral closure (Section 17, tag 0CEI, printed p. 57; Algebraic Curves,
Lemma 17.2, tag 0CDU, registered as `stacks-project-ed88ff78-algebraic-curves`,
printed p. 36).

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page
`p + 7`), §9.2, Definition 6 and the paragraph after it (semistable curves
and ordinary double points, printed pp. 245–246), and Theorem 7 (printed
p. 246): after a finite separable extension `K'` of `K` there is a regular,
hence normal, proper flat semistable model over the integral closure `R'` of
`R` in `K'`. The statement is the localization of this model at the maximal
ideals of `R'`; the Markdown of the statement module explains the
translation. Condition (ii) of Definition 6 requires
`dim H¹(X_s, 𝒪_{X_s}) = g` for the fibre `X_s` over every geometric point
`s` of the base, the special fibre included; this equality of arithmetic
genera on all geometric fibres is not part of `IsSemistableCurve`.

Bosch, Lütkebohmert and Raynaud state Theorem 7 without proof, referring to
Deligne and Mumford and to Artin and Winters. Deligne and Mumford (*The
irreducibility of the space of curves of given genus*, Publ. Math. IHÉS 36
(1969)), Corollary 2.7, printed p. 92, prove stable reduction for smooth
geometrically irreducible curves of genus at least two: after a finite
algebraic extension `L` of `K` there is a stable curve over the integral
closure of `R` in `L` with generic fibre the base change of the curve. They
deduce it from their Proposition 2.3 and Theorem 2.4 together with the
semistable reduction theorem for abelian varieties. The formulation for all
genera, with a finite separable extension and a regular semistable model,
is the one of Theorem 7 of Bosch, Lütkebohmert and Raynaud. Artin and
Winters (*Degenerate fibres and stable reduction of curves*, Topology 10
(1971)) argue through regular models and torsion in the Picard group of the
special fibre; the Semistable Reduction chapter of the Stacks Project uses
their method (Section 1, tag 0C2Q, printed pp. 1–2), and this module
follows that chapter. The proof in this module uses no statement on the
reduction of abelian varieties.
