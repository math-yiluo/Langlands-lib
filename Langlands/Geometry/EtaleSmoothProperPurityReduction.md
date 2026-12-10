# The deduction of purity for a lisse reduction system on a smooth proper scheme

The module `Langlands.Geometry.EtaleSmoothProperPurityReduction`, namespace
`Langlands.Geometry.EtaleSmoothProperPurity`, proves `SmoothProperPurityReductionStatement`
(module `Langlands.Geometry.EtaleSmoothProperPurityInputs`) by the theorem
`smoothProperPurityReduction`. The statement says that seven inputs imply
`SmoothProperLisseSystemPurityStatement` (module `Langlands.Geometry.EtaleSmoothProperPurity`),
which is Deligne, *La conjecture de Weil. II*, Corollaire 3.3.6 (printed p. 206), for the
Library's λ-adic cohomology `K ⊗ lim_n Hⁱ(X, S_n)` of a lisse reduction system. The inputs are
five statements of the modules `Langlands.Geometry.LambdaAdicWeilSheaf` and
`Langlands.Geometry.LambdaAdicComparison` (`LambdaAdicComparisonStatement`,
`LambdaAdicWeilSheafStatement`, `GeometricFibreIndependenceStatement`,
`PointwisePurityTransportStatement`, `PureEigenvalueWeilNumberStatement`) and the two statements
`CoefficientPresentationExistenceStatement` and `SmoothLisseWeilSheafPurityStatement`. The page
`EtaleSmoothProperPurityInputs.md` explains the inputs and their sources; this page describes the
Lean proof. The route is the one of the note `notes/geometry/lambda-adic-weil-sheaf-bridge.md`,
section *Deduction of the two purity statements*.

Notation: `ℚ̄_ℓ` is `PadicAlgCl ℓ`, `k̄` is `AlgebraicClosure k`, and `X̄` is the package's
geometric fibre `(geometricFibre k X₀).base.left`, the pullback of the structure morphism of `X₀`
along `Spec k̄ → Spec k`, with projections `p : X̄ → X₀`
(`Scheme.Hom.geometricFiberProj`) and `a : X̄ → Spec k̄`
(`Scheme.Hom.geometricFiberToAlgebraicClosure`).

## Auxiliary results

### Eigenvalues

| Declaration | Statement |
| --- | --- |
| `hasEigenvalue_of_comp_eq` | if `e : M ≃ₗ[R] N` satisfies `e ∘ f = g ∘ e`, every eigenvalue of `f` is one of `g` |
| `exists_hasEigenvalue_baseChange_of_hasEigenvalue` | for `T` on a finite-dimensional `K`-space, an algebraically closed `K`-algebra `A`, `ι : K →+* ℂ` and `ι' : A →+* ℂ` with `ι' ∘ (K → A) = ι`, every eigenvalue `z` of `T ⊗ ℂ` (along `ι`) is `ι' β` for an eigenvalue `β` of `T ⊗ A` |
| `hasEigenvalue_baseChange_of_comp_eq` | if `e ∘ f = g ∘ e`, every eigenvalue of `f ⊗ A` is one of `g ⊗ A` |
| `symm_comp_eq_comp_symm` | if `e ∘ f = g ∘ e`, then `e⁻¹ ∘ g = f ∘ e⁻¹` |
| `exists_hasEigenvalue_of_hasEigenvalue_pow` | on a finite-dimensional space over an algebraically closed field, for `j > 0` every eigenvalue of `Φ ^ j` is `α ^ j` for an eigenvalue `α` of `Φ` |

`hasEigenvalue_of_comp_eq` carries an eigenvector `x` to the eigenvector `e x`, and
`hasEigenvalue_baseChange_of_comp_eq` applies it to the base change `e ⊗ A` of `e`
(`LinearEquiv.baseChange`, with `LinearMap.baseChange_comp`).
`exists_hasEigenvalue_baseChange_of_hasEigenvalue` uses that the eigenvalues of a base change are
the roots of the mapped characteristic polynomial (`Module.End.hasEigenvalue_iff_isRoot_charpoly`,
`LinearMap.charpoly_baseChange`): the characteristic polynomial `χ` of `T` splits over `A`, so
the roots of `χ` mapped to `ℂ` along `ι = ι' ∘ (K → A)` are the images under `ι'` of the roots of
`χ` mapped to `A` (`Polynomial.Splits.roots_map`). `exists_hasEigenvalue_of_hasEigenvalue_pow`
is the spectral mapping theorem for polynomials, `spectrum.map_pow_of_pos`, together with
`Module.End.hasEigenvalue_iff_mem_spectrum`.

### Coefficients

Let `P : CoefficientPresentation ℓ 𝒪 K` be a coefficient presentation, with embedding
`P.embedding : K →+* ℚ̄_ℓ` and extension of scalars `extendedLambdaModules P` from systems of
`𝒪`-modules to `ℚ̄_ℓ`-modules.

| Declaration | Statement |
| --- | --- |
| `exists_comp_embedding_eq` | every `ι : K →+* ℂ` is `ι' ∘ P.embedding` for some `ι' : ℚ̄_ℓ →+* ℂ` |
| `exists_hasEigenvalue_extendedLambdaModules` | for an endomorphism `f` of a system `D` with `K ⊗ lim D` finite-dimensional and `ι = ι' ∘ P.embedding`, every eigenvalue `z` of the operator of `f` on `K ⊗ lim D` extended to `ℂ` by `ι` is `ι' β` for an eigenvalue `β` of `(extendedLambdaModules P).map f` |
| `isWeilNumber_of_conj_frobenius_pow` | see below |

`exists_comp_embedding_eq`: `ℚ̄_ℓ` is algebraic over the finite intermediate field
`P.stage` (algebraic over `ℚ_ℓ`, `Algebra.IsAlgebraic.tower_top`), and `ℂ` is algebraically
closed, so the embedding `ι ∘ P.fieldEquiv⁻¹` of `P.stage` extends to `ℚ̄_ℓ`
(`IsAlgClosed.lift`). `exists_hasEigenvalue_extendedLambdaModules` applies
`exists_hasEigenvalue_baseChange_of_hasEigenvalue` with `A = ℚ̄_ℓ`, made a `K`-algebra by
`P.embedding`; the base change of `K ⊗ lim D` to `ℚ̄_ℓ` is the underlying module of
`(extendedLambdaModules P).obj D` up to `ULift`, and `ULift.moduleEquiv` conjugates the two
operators.

**`isWeilNumber_of_conj_frobenius_pow`.** Its data: the pure eigenvalue criterion
`PureEigenvalueWeilNumberStatement`; `P`; an endomorphism `f` of a system `D` with `K ⊗ lim D`
finite-dimensional; a `ℚ̄_ℓ`-module `N` with an isomorphism
`c : N ≅ (extendedLambdaModules P).obj D`; a Frobenius module `M` and a linear isomorphism
`e : N ≃ M` with `e ∘ (c ≫ (extendedLambdaModules P).map f ≫ c⁻¹) = Frʲ ∘ e`, `j > 0`; `q > 1`
and `w : ℤ` such that `M` is `ι'`-pure of weight `w` relative to `q` for every
`ι' : ℚ̄_ℓ →+* ℂ`. The conclusion: for every `ι : K →+* ℂ`, every eigenvalue `z` of the operator
of `f` on `K ⊗ lim D` extended to `ℂ` by `ι` is a Weil number of weight `w` for `q ^ j`. Proof:
`exists_comp_embedding_eq` gives `ι'` with `ι = ι' ∘ P.embedding`, and
`exists_hasEigenvalue_extendedLambdaModules` gives an eigenvalue `β` of
`(extendedLambdaModules P).map f` with `z = ι' β`. The isomorphism `c⁻¹ ≫ e` conjugates that map
to `Frʲ`, so `β` is an eigenvalue of `Frʲ` (`hasEigenvalue_of_comp_eq`) and
`exists_hasEigenvalue_of_hasEigenvalue_pow` writes `β = αʲ` for an eigenvalue `α` of `Fr`. By
purity `‖ι'' α‖ = q ^ (w / 2)` for every `ι''`, and the second part of the pure eigenvalue
criterion says that `ι' (αʲ)` is a Weil number of weight `w` for `q ^ j`.

### Squares

| Declaration | Statement |
| --- | --- |
| `exists_specIso_of_isAlgClosure` | for algebraic closures `Ω`, `Ω'` of `k` there is `eΩ : Spec Ω' ≅ Spec Ω` with `eΩ ≫ (Spec Ω → Spec k) = (Spec Ω' → Spec k)` |
| `exists_iso_of_isPullback` | for pullback squares `(Ω, pr, s)` and `(Ω', pr', s')` of `f₀ : X₀ → Spec k` along `Spec Ω → Spec k` and `Spec Ω' → Spec k`, and `eΩ` as above, there is `g : X' ≅ X` with `g ≫ pr = pr'` and `g ≫ s = s' ≫ eΩ` |
| `isPointwisePure_of_iso` | in the situation of `exists_iso_of_isPullback`, given `GeometricFibreIndependenceStatement`, if `L` is pointwise pure of weight `w` for `(Ω, pr, s)` (`IsPointwisePure f₀ pr s L K w`) then it is for `(Ω', pr', s')` |

`exists_specIso_of_isAlgClosure` is `Spec` applied to the `k`-isomorphism
`IsAlgClosure.equiv k Ω Ω'`. In `exists_iso_of_isPullback`, `(Ω', pr', s' ≫ eΩ)` is again a
pullback square of `f₀` along `Spec Ω → Spec k` (`IsPullback.of_iso`), and `g` is the comparison
isomorphism of two pullbacks of the same cospan (`IsPullback.isoIsPullback`).

**`isPointwisePure_of_iso`.** Let `j > 0` and `Fj'` an endomorphism of `X'` with
`Fj' ≫ pr' = pr' ≫ Φ₀ʲ` and `Fj' ≫ s' = s'`, where `Φ₀ = f₀.modelFrobenius`; let `y'` be a point
of `X'` with values in `Ω'` fixed by `Fj'`, `ι : K →+* ℂ` and `z` an eigenvalue of the local
operator at `y'` extended to `ℂ`. The endomorphism `Fj = g⁻¹ ≫ Fj' ≫ g` of `X` satisfies
`Fj ≫ pr = pr ≫ Φ₀ʲ` and `Fj ≫ s = s`, and `y = eΩ⁻¹ ≫ y' ≫ g` is a point of `X` with values in
`Ω` fixed by `Fj`, with `y' ≫ g = eΩ ≫ y`. The local part of
`GeometricFibreIndependenceStatement` gives a `K`-linear isomorphism conjugating the local
operator at `y` to the one at `y'`; its inverse conjugates back (`symm_comp_eq_comp_symm`), so `z`
is an eigenvalue of the local operator at `y` extended to `ℂ`
(`hasEigenvalue_baseChange_of_comp_eq`), and pointwise purity for `(Ω, pr, s)` makes `z` a Weil
number of weight `w` for `|k|ʲ`.

## The theorem `smoothProperPurityReduction`

Introduce the seven inputs and the data of `SmoothProperLisseSystemPurityStatement`: the finite
field `k`, the algebraic closure `Ω`, `f₀ : X₀ → Spec k` smooth and proper, the pullback square
`(Ω, pr, s)`, the coefficient ring `𝒪` with fraction field `K` and residue characteristic
different from `char k`, the lisse reduction system `L` pointwise pure of weight `w`, `j > 0`, the
lift `Fj` with `Fj ≫ pr = pr ≫ Φ₀ʲ` and `Fj ≫ s = s`, `ι : K →+* ℂ`, the degree `i` and an
eigenvalue `z` of the Frobenius operator on `K ⊗ lim_n Hⁱ(X, S_n)` extended to `ℂ` by `ι`.

1. **Coefficients.** Let `ℓ` be the characteristic of the residue field of `𝒪`; it is prime
   (`CharP.char_is_prime`, the residue field being finite).
   `CoefficientPresentationExistenceStatement` gives a presentation `P` of `K` in `ℚ̄_ℓ`. The
   proof installs `f₀` as the structure morphism of `X₀` over `Spec k` and the facts
   `ringChar k ≠ ℓ`, `char k̄` prime and `char k̄ ≠ ℓ` (`Algebra.ringChar_eq`,
   `FiniteField.ringChar_prime`).
2. **Comparison and Weil sheaf data.** `LambdaAdicComparisonStatement` gives comparison data `D`
   over `k̄`. With the lisse system `L` as an object `L'` of `LisseSystems 𝒪 X₀`,
   `LambdaAdicWeilSheafStatement` gives Weil sheaf data `W` with the closed-point stalk
   compatibility (S) and, `X̄` being proper over `k̄`, the cohomology compatibility (C)
   (`WeilSheafData.CohomologyFrobenius`). The derived category of étale sheaves of `𝒪`-modules
   on `X̄` used here is Mathlib's `HasDerivedCategory.standard`; properness of `a` holds by
   base change.
3. **The two squares.** `(k̄, p, a)` is a pullback square of `f₀` along
   `Spec k̄ → Spec k` (`IsPullback.of_hasPullback`). `exists_specIso_of_isAlgClosure` gives
   `eΩ : Spec k̄ ≅ Spec Ω` over `Spec k`, and `exists_iso_of_isPullback` an isomorphism
   `g : X̄ ≅ X` with `g ≫ pr = p` and `g ≫ s = a ≫ eΩ`.
4. **Punctual purity.** `isPointwisePure_of_iso` makes `L` pointwise pure of weight `w` for the
   package's square `(k̄, p, a)`, and `PointwisePurityTransportStatement`, with (S), makes the Weil
   sheaf `W.weilSheaf` punctually `ι'`-pure of weight `w` for every `ι' : ℚ̄_ℓ →+* ℂ`.
5. **The lift on `X̄`.** `F̄j = g ≫ Fj ≫ g⁻¹` satisfies `F̄j ≫ p = p ≫ Φ₀ʲ` (from
   `g⁻¹ ≫ p = pr`) and `F̄j ≫ a = a` (from `g⁻¹ ≫ a = s ≫ eΩ⁻¹`), so it is an endomorphism of `X̄`
   over `k̄`.
6. **Moving the eigenvalue to `X̄`.** The cohomology part of
   `GeometricFibreIndependenceStatement`, for the squares `(Ω, pr, s)` and `(k̄, p, a)` and the
   lifts `Fj` and `F̄j`, gives a `K`-linear isomorphism conjugating the Frobenius operator of `Fj`
   on `K ⊗ lim_n Hⁱ(X, S_n)` to that of `F̄j` on `K ⊗ lim_n Hⁱ(X̄, S̄_n)`, where `S̄` is the
   pullback of `L` along `p`. By `hasEigenvalue_baseChange_of_comp_eq`, `z` is an eigenvalue of
   the latter operator extended to `ℂ` by `ι`. This operator is, by definition, the Frobenius
   operator of the coefficient `fibreFrobeniusCoefficient X₀ D.realization L' j F̄j` of the
   module `Langlands.Geometry.LambdaAdicWeilSheaf`.
7. **Purity of the Weil sheaf cohomology.** `SmoothLisseWeilSheafPurityStatement`, applied to
   the lisse, punctually `ι'`-pure Weil sheaf `W.weilSheaf` on `X₀`, smooth and proper over `k`,
   makes `W.weilSheaf.cohomology i` `ι'`-pure of weight `w + i` over `k`, that is relative to
   `q = |k|`, for every `ι'`; `q > 1` since `k` is finite and nontrivial.
8. **Conclusion.** (C), for the degree `i`, `j` and the lift `F̄j` over `k̄`, gives a linear
   isomorphism `e` from `Hⁱ` of the derived carrier of the Weil sheaf to
   `W.weilSheaf.cohomology i` that conjugates the operator of step 6, extended to `ℚ̄_ℓ` and
   carried by `c = Hⁱ(W.iso⁻¹) ≫ (D.cohomologyIso)⁻¹`, to `Frʲ`. `D.finiteDimensional` makes
   `K ⊗ lim_n Hⁱ(X̄, S̄_n)` finite-dimensional. `isWeilNumber_of_conj_frobenius_pow`, with `c`,
   `e`, `q = |k|` and the weight `i + w`, makes `z` a Weil number of weight `i + w` for `|k|ʲ`.

## Sources

- P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), Corollaire 3.3.6,
  printed p. 206 (source ID `deligne-1980-weil-ii`).
- Note `notes/geometry/lambda-adic-weil-sheaf-bridge.md`, section *Deduction of the two purity
  statements*.
