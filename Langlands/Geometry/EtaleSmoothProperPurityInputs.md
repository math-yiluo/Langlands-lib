# Inputs of purity for a lisse reduction system on a smooth proper scheme

The module `Langlands.Geometry.EtaleSmoothProperPurityInputs`, namespace
`Langlands.Geometry.EtaleSmoothProperPurity`, splits `SmoothProperLisseSystemPurityStatement`
(module `Langlands.Geometry.EtaleSmoothProperPurity`) into inputs. It states two facts that the
modules `Langlands.Geometry.LambdaAdicComparison` and `Langlands.Geometry.LambdaAdicWeilSheaf` do
not contain, and states that these two together with five statements of those modules imply
`SmoothProperLisseSystemPurityStatement`. It proves none of these propositions.

`SmoothProperLisseSystemPurityStatement` is Deligne, *La conjecture de Weil. II*, Corollaire
3.3.6 (printed p. 206), for the Library's λ-adic cohomology `K ⊗ lim_n Hⁱ(X, S_n)` of a lisse
reduction system. Let `X₀` be smooth and proper over a finite field `k` by `f₀`, and let
`(Ω, pr, s)` be a pullback square of `f₀` along `Spec Ω → Spec k` for an algebraic closure `Ω`
of `k`, with `pr : X → X₀` and `s : X → Spec Ω`. Let `𝒪` be a complete discrete valuation ring
of characteristic zero with finite residue field of characteristic different from that of `k`,
and `K` its fraction field. Let `L` be a lisse reduction system of `𝒪`-modules on `X₀` that is
pointwise pure of weight `w` (`IsPointwisePure f₀ pr s L K w`), and `S` its pullback to `X`.
For every `j > 0` let `Fj : X → X` be a lift over `Spec Ω` of the `j`-th power `Φ₀ʲ` of the
model Frobenius `Φ₀ = f₀.modelFrobenius` of `X₀`, that is, an endomorphism with
`Fj ≫ pr = pr ≫ Φ₀ʲ` and `Fj ≫ s = s`; it defines the Frobenius coefficient
`S ⋙ Fj^* ⟶ S` and with it the Frobenius operator on `Hⁱ(X, S_n)`. Then for every
`ι : K →+* ℂ` and every degree `i` the eigenvalues of the Frobenius operator on
`K ⊗ lim_n Hⁱ(X, S_n)`, extended to `ℂ` by `ι`, are Weil numbers of weight `i + w` for
`|k|ʲ`. For nonempty `X` (for instance the projective line over `Ω`), the condition
`Fj ≫ s = s` excludes the absolute `|k|`-power Frobenius of `X`: it also lifts `Φ₀` along `pr`,
but it induces on `Spec Ω` the `|k|`-power Frobenius, which is not the identity. (For empty `X`
the identity is the only endomorphism, and it satisfies both equations.)

The deduction is the one of the note `notes/geometry/lambda-adic-weil-sheaf-bridge.md`, section
*Deduction of the two purity statements*: move from the square `(Ω, pr, s)` of the statement to
the package's geometric fibre `X̄ = X₀ ×_k AlgebraicClosure k`, take comparison data `D` and Weil
sheaf data `W` for the system, transport pointwise purity to punctual purity of the Weil sheaf
`W.weilSheaf`, apply the package's purity theorem for lisse Weil sheaves, and come back to the
eigenvalues of the Frobenius operator through the cohomology compatibility (C) of `W`
(`WeilSheafData.CohomologyFrobenius`), the extension of scalars along the coefficient
presentation and the pure eigenvalue criterion.

Notation: `ℚ̄_ℓ` is the coefficient field `PadicAlgCl ℓ` of the package weil-conjectures, a
`WeilSheaf k₀ ℓ X` is a Weil sheaf on `X` with `ℚ̄_ℓ`-coefficients in the sense of the package,
`F.cohomology i` is its Frobenius module `Hⁱ(X ⊗ k̄₀, F)`, and
`FrobeniusModule.IsPureOfWeightOver k₀ ι M w` says that every eigenvalue `α` of the Frobenius of
`M` has `‖ι α‖ = |k₀| ^ (w / 2)`.

## The statements

| Declaration | Content | Source |
| --- | --- | --- |
| `SmoothLisseWeilSheafPurityStatement` | For `X` smooth and proper over a finite field `k₀`, a prime `ℓ ≠ char k₀`, a lisse Weil sheaf `F` on `X` punctually `ι`-pure of weight `w` (`ι : ℚ̄_ℓ →+* ℂ`, `w : ℝ`) and every `i : ℤ`, `F.cohomology i` is `ι`-pure of weight `w + i` over `k₀`. | Weil II, Corollaire 3.3.6, p. 206; package theorem `AlgebraicGeometry.WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse` for pure relative dimension |
| `CoefficientPresentationExistenceStatement` | A complete discrete valuation ring `𝒪` of characteristic zero with finite residue field of characteristic `ℓ`, with fraction field `K`, has a coefficient presentation `CoefficientPresentation ℓ 𝒪 K`. | Derived: the note, *The coefficient presentation at the endpoint* |
| `SmoothProperPurityReductionStatement` | The five bridge statements and the two statements above imply `SmoothProperLisseSystemPurityStatement`. | Derived: the note, *Deduction of the two purity statements* |

### `SmoothLisseWeilSheafPurityStatement`

The scheme `X` is a `Scheme.{u}` with `X.Over (Spec k₀)` whose structure morphism is proper and
smooth; the hypotheses of quasi-compactness, quasi-separatedness and local finite type that
`WeilSheaf.cohomology` needs follow from these. For a lisse Weil sheaf `F` on `X` that is
punctually `ι`-pure of weight `w`, the statement asserts
`(F.cohomology i).IsPureOfWeightOver k₀ ι (w + i)` for every `i : ℤ`.

This is the fixed-embedding form of the proper case of Deligne's Corollaire 3.3.6, in the
package's language. In the proper case the image of compactly supported cohomology in ordinary
cohomology is all of `Hⁱ`. Weights are taken with respect to one fixed embedding
`ι : ℚ̄_ℓ →+* ℂ` and are real numbers, as in Weil II (1.2.6), printed p. 154, where Deligne
notes that all later arguments treat each isomorphism `ι` separately. The package
proves it as `AlgebraicGeometry.WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse` under the
additional hypothesis `SmoothOfRelativeDimension d` for some `d`. The statement here drops that
hypothesis: a smooth morphism has locally constant relative dimension, so `X` is the disjoint
union of finitely many open and closed subschemes of pure relative dimension, each smooth and
proper over `k₀`, and the cohomology of `F` is the direct sum, as Frobenius modules, of the
cohomologies of its restrictions to them, which are lisse and punctually pure of weight `w`. The
note (joint 5) records that neither Mathlib nor the package has a public statement of this
decomposition.

### `CoefficientPresentationExistenceStatement`

For a ring `𝒪` that is a domain, a discrete valuation ring of characteristic zero, complete for
its maximal ideal and with finite residue field, a fraction field `K` of `𝒪` and a prime `ℓ`
equal to the characteristic of the residue field, the statement asserts that
`CoefficientPresentation ℓ 𝒪 K` (module `Langlands.Geometry.LambdaAdicRealization`) is
nonempty: there are a finite intermediate field `E` of `ℚ̄_ℓ / ℚ_ℓ`, a ring isomorphism `K ≃ E`
and a ring isomorphism `𝒪 ≃ 𝒪_E` onto the elements of `E` of norm at most `1`, compatible with
`𝒪 → K`.

Its proof, after the note: `𝒪` is a finite free `ℤ_ℓ`-module, since it is `ℓ`-adically complete
and `𝒪 / ℓ𝒪` is finite, so `K` is a finite extension of `ℚ_ℓ`; a `ℚ_ℓ`-embedding of `K` into the
algebraically closed field `ℚ̄_ℓ` has a finite intermediate field `E` as image, and it carries
`𝒪`, the integral closure of `ℤ_ℓ` in `K`, onto the elements of `E` integral over `ℤ_ℓ`, which
are those of norm at most `1`. The purity statements of `Langlands.Geometry.EtaleSmoothProperPurity`
quantify over such rings and supply no presentation, while the comparison statements quantify
over a supplied presentation; this statement connects the two.

### `SmoothProperPurityReductionStatement`

The statement is the implication

```
LambdaAdicComparisonStatement.{u, u + 1, u + 1, wR} →
LambdaAdicWeilSheafStatement.{u, u + 1, u + 1, wR} →
GeometricFibreIndependenceStatement.{u, wX, u + 1, wR} →
PointwisePurityTransportStatement.{u, u + 1, u + 1, wR} →
PureEigenvalueWeilNumberStatement →
CoefficientPresentationExistenceStatement.{u} →
SmoothLisseWeilSheafPurityStatement.{u} →
SmoothProperLisseSystemPurityStatement.{u, wX, wR}
```

The universe levels are those the deduction uses. The derived category of étale sheaves of
`𝒪`-modules on the package's geometric fibre `X̄` is the standard one of Mathlib
(`HasDerivedCategory.standard`), which lives in universe `u + 1` for sheaves on a
`Scheme.{u}`; this fixes the second and third level of the comparison data and of the Weil sheaf
data, and the third level of the independence statement, whose second scheme is `X̄`. The
derived category of `𝒪`-modules (level `wR`) and the derived category of étale sheaves on the
scheme `X` of the target (level `wX`, the first scheme of the independence statement) are those
of the target statement.

The steps of the deduction, for the data of `SmoothProperLisseSystemPurityStatement`:

1. `CoefficientPresentationExistenceStatement` gives a presentation `P` of `K` in `ℚ̄_ℓ`, with
   `ℓ` the residue characteristic of `𝒪`.
2. With `X₀` over `Spec k` by `f₀`, the package's square `(AlgebraicClosure k, p, a)` of the
   geometric fibre and the square `(Ω, pr, s)` of the statement are both pullback squares of
   `f₀`; an isomorphism of algebraic closures over `k` gives an isomorphism `g : X ≅ X̄` of the
   two squares. The lift `Fj` of the statement, with `Fj ≫ pr = pr ≫ Φ₀ʲ` and `Fj ≫ s = s`,
   corresponds to the endomorphism `F̄j = g⁻¹ ≫ Fj ≫ g` of `X̄`, with `F̄j ≫ p = p ≫ Φ₀ʲ` and
   `F̄j ≫ a = a`, a lift of `Φ₀ʲ` over `Spec (AlgebraicClosure k)`.
3. `GeometricFibreIndependenceStatement` carries pointwise purity from `(Ω, pr, s)` to the
   package's square (its local part) and conjugates the Frobenius operator of `Fj` on the
   cohomology of `X` to that of `F̄j` on the cohomology of `X̄` (its cohomology part).
4. `LambdaAdicComparisonStatement` gives comparison data `D` over `AlgebraicClosure k`, and
   `LambdaAdicWeilSheafStatement` Weil sheaf data `W` for the lisse system `L`, satisfying (S)
   and, `X̄` being proper over `AlgebraicClosure k`, (C).
5. `PointwisePurityTransportStatement` makes `W.weilSheaf` punctually `ι'`-pure of weight `w`
   for every `ι' : ℚ̄_ℓ →+* ℂ`, and `SmoothLisseWeilSheafPurityStatement` makes
   `W.weilSheaf.cohomology i` `ι'`-pure of weight `w + i`.
6. By (C), the characteristic polynomial of the Frobenius operator on `K ⊗ lim_n Hⁱ(X̄, S_n)`,
   finite-dimensional by `D`, mapped along the embedding `K → ℚ̄_ℓ` of `P`, is that of the
   `j`-th power of the Frobenius of `W.weilSheaf.cohomology i`. An eigenvalue `z` of the
   operator extended to `ℂ` by `ι` is therefore `ι' (αʲ)` for an eigenvalue `α` of that
   Frobenius and an embedding `ι'` extending `ι` along `K → ℚ̄_ℓ`, and
   `PureEigenvalueWeilNumberStatement` makes it a Weil number of weight `i + w` for `|k|ʲ`.

## Sources

- P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), Corollaire 3.3.6,
  printed p. 206, and (1.2.6), printed p. 154 (source ID `deligne-1980-weil-ii`).
- Package weil-conjectures, `WeilConjectures/ZetaFunction/LissePurity.lean`,
  `AlgebraicGeometry.WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse`.
- Note `notes/geometry/lambda-adic-weil-sheaf-bridge.md`: joint 5 (the decomposition by relative
  dimension), *Deduction of the two purity statements* and *The coefficient presentation at the
  endpoint*.
