# Proof that Bruhat slopes are contractions for a Weyl-invariant Hermitian norm

The module `Langlands.Global.AdelicBruhatSlopeContractionProof` proves
`Langlands.Global.BruhatSlopeContractionStatement` (module
`Langlands.Global.AdelicEisensteinConstantTermPartsPremises`) as the theorem
`Langlands.Global.bruhatSlopeContraction`. The auxiliary results are in
the namespace `Langlands.Global.BruhatSlopeContraction`. The axioms used are `propext`,
`Classical.choice` and `Quot.sound`.

## Statement proved

`F` is a number field and `G` a connected reductive group over `F` with maximal split torus
`ι : T → G` and generic cocharacter `ν`. `𝓕 = StandardParabolicFamily.ofMaximalSplitTorus` is the
standard parabolic family. There are `m` and a `ℂ`-linear isomorphism
`e0 : 𝔞_{0,ℂ}^* = ℂ ⊗ X^*(T) ≃ EuclideanSpace ℂ (Fin m)` with the following property. Take
standard indices `I`, `R`, standard Bruhat data `b` for `(P_I, P_R)`, a cell `s` of `b` and
`λ ∈ 𝔞_{P_I,ℂ}^*`. Write `[sλ]_R` for the slope `(b.piece s).exponentSlope` of the cell and
`|_T` for restriction of parameters along `torusToParabolic`. Then
`‖e0 ([sλ]_R|_T)‖ ≤ ‖e0 (λ|_T)‖`. The same `e0` works for every choice of `I`, `R`, `b`,
`s` and `λ`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
in *On Certain L-Functions*, Clay Math. Proc. 13 (2011), pp. 309–331, Corollary 2, printed p. 323
(PDF p. 332 of the volume). Source ID
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`, SHA-256
`760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.

Proposition 4 (p. 321) expands the constant term along `Q` into Bruhat summands. For `R ⊆ Q`,
equation (13) (p. 322) bounds the remainder exponents `E_R(ℰ_Q(φ, λ))` by the union of
`[w(E_{P_w}(φ) + λ)]_R` over the cells of `R\G/P` that map to remainder cells of `Q\G/P` under
`ι_{Q,R}`. The contributions to `E_R(ℳ_Q(φ, λ))` come from (12) and the nested constant-term
formula preceding it. Corollary 2 places both exponent multisets for regular `λ` in a ball
of radius `‖λ‖ + k` around `0`. The theorem proves the contraction of the linear part
`λ ↦ [wλ]_R` for the Hermitian norm associated with a Weyl-invariant real inner product.

## Imports

- `Langlands.Global.AdelicCuspidalExponentNonexistenceReduction` for
  `StandardParabolicFamily.re_complexParameterPairing_cocharacterFunctional` and
  `StandardParabolicFamily.realExponent_mem_corootAnnihilator_of_le`.
- `Langlands.Global.AdelicEisensteinConstantTermPartsPremises` for the target proposition,
  `exponentSlope` and the standard Bruhat data.
- `Langlands.Global.AdelicNestedExponentPairingProof` for
  `StandardParabolicFamily.complexParameterPairing_nestedExponentRestrict`.
- `Langlands.Global.AdelicStandardBruhatParameter` for
  `StandardParabolicFamily.standardBruhatParameter`.
- `Langlands.Global.StandardChamberWeylRealization` for
  `torusToParabolic_eq_leviTorusHom_comp`.
- `Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics` for
  `ArthurRelative.exists_isWeylInvariantInnerProduct`.
- `Langlands.GroupScheme.Rational.LanglandsInvariantForm` for
  `corootAnnihilator_eq_orthogonal`.
- `Langlands.Geometry.Building.FiniteRealTorusSpace` for
  `IsSplitTorus.finite_realCharacterSpace`.
- `Langlands.LinearAlgebra.ObtuseBasisCones` for `positiveFormCore`.
- The Mathlib modules `LinearAlgebra.TensorProduct.Basis` for base change of bases and
  `Analysis.InnerProductSpace.PiL2` for orthonormal coordinates in `EuclideanSpace` and its
  squared-norm formula.

`parameterRealPart_pullback`, `rootAnnihilator_eq_cocharacterAnnihilator` and
`characterAnnihilator_cocharacterAnnihilator` are available through these imports.

## Hermitian coordinates

For an abelian group `X`, `reMap` and `imMap : ℂ ⊗[ℤ] X → ℝ ⊗[ℤ] X` apply `Re` and `Im` to the
scalar factor. For `X = X^*(T)`, `reMap` is by definition the Library's `parameterRealPart`.

`reMap_I_smul` shows that `reMap (i z) = −imMap z`. This holds on pure tensors because
`Re(i s) = −Im s`, and extends by additivity.

In `exists_hermitianCoordinates`, let `ℝ ⊗[ℤ] X` be finite-dimensional and `B` symmetric and
positive definite on it. The imported `positiveFormCore` gives a real inner product structure
with inner product `B`. Take the underlying basis `u` of `stdOrthonormalBasis` in this
structure. Since the orthonormal coordinates are isometric, `EuclideanSpace.norm_sq_eq`
gives `B(w, w) = Σ_j (u.repr w j)²`.

The equivalence `e : ℂ ⊗[ℤ] X ≃ EuclideanSpace ℂ (Fin m)` composes the identification
`ℂ ⊗[ℤ] X ≃ ℂ ⊗[ℝ] (ℝ ⊗[ℤ] X)` from `AlgebraTensorModule.cancelBaseChange`, the coordinates of
`u.baseChange ℂ`, and the inverse of `WithLp.linearEquiv`. On pure tensors and then by
additivity, the `j`-th coordinate of `e z` is
`u.repr (reMap z) j + i · u.repr (imMap z) j`. Summing the squared moduli of the coordinates with
`Complex.normSq_add_mul_I` gives `‖e z‖² = B(reMap z, reMap z) + B(imMap z, imMap z)`.
The second term is also `B(reMap (i z), reMap (i z))` by `reMap_I_smul` and bilinearity.

## The contraction on real parts

For `q ≤ p`, `pair_nestedExponentRestrict` takes the real part of the equality in
`StandardParabolicFamily.complexParameterPairing_nestedExponentRestrict` at
`H ∈ rootAnnihilator T p`. It uses the torus maps `torus_q ≫ l_q` and `torus_p ≫ l_p`
through the two Levis. The imported `re_complexParameterPairing_cocharacterFunctional`
rewrites each real part as a real pairing with `H` whose first argument is `realExponent`
of the corresponding parameter. By definition, `realExponent` uses `chamberEmbedding`
to restrict the real part along the torus map through the Levi.

In `slope_realPart_le`, take a Bruhat piece `pc` from `(I, J)` with source `I₁ ≤ I`,
target `J₁ ≤ J` and normalizing point `n`. Take a retraction `π : P_{J₁} → M_{J₁}` with
`l_{J₁} ≫ π = 1` and set `λ' = weylParameter l_{I₁} pc.conjugation π (λ|_{P_{I₁}})`.
Then `[sλ]_J = nestedExponentRestrict λ'` by definition. Write `x = realExponent I λ`,
`a = realExponent J₁ λ'` and `y = realExponent J [sλ]_J`. The imported
`standardBruhatParameter` gives `a = [n] · x` from the source inclusion, the retraction
identity and the Bruhat piece's Weyl conjugation. Weyl invariance gives `B(a, a) = B(x, x)`.

The theorem `realExponent_mem_corootAnnihilator_of_le` places `y` in the coroot annihilator
of `J` for the family's reflection data. Since the simple roots of `J` are relative roots,
`corootAnnihilator_eq_orthogonal` identifies that annihilator with the `B`-orthogonal
complement of `rootSpanReal J`. The difference `a − y` pairs to zero with `rootAnnihilator T J`
by `pair_nestedExponentRestrict`. This annihilator is the cocharacter annihilator of
`rootSpanReal J` by `rootAnnihilator_eq_cocharacterAnnihilator`. The split torus has a
perfect real pairing, so `characterAnnihilator_cocharacterAnnihilator` puts `a − y` in
`rootSpanReal J`.

In `bilin_le_of_sub_mem`, `positiveFormCore` equips the real space with the inner product
`B`. The vectors `a − y` and `y` are orthogonal, so `norm_add_sq_eq_norm_sq_add_norm_sq_real`
gives `B(a, a) = B(a − y, a − y) + B(y, y)`. Nonnegativity gives
`B(y, y) ≤ B(a, a) = B(x, x)`.

## The proof of `bruhatSlopeContraction`

1. `ArthurRelative.exists_isWeylInvariantInnerProduct` gives a Weyl-invariant inner product `B`
   on `𝔞_0^*`.
2. `𝔞_0^*` is finite-dimensional (`IsSplitTorus.finite_realCharacterSpace`, since `T` is a
   split torus). So `exists_hermitianCoordinates` applied to `B` gives `m` and `e0` with
   `‖e0 z‖² = B(Re z, Re z) + B(Re(i z), Re(i z))`. This `e0` is the one in the statement.
3. Fix `I`, `R`, `b`, `s` and `λ`. The cell supplies the target inclusion `b.targetIndex_le s`
   and retraction `π = b.targetLeviRetraction s` with identity `targetLeviRetraction_comp`.
   The theorem `torusToParabolic_eq_leviTorusHom_comp` identifies the restriction map
   `torusToParabolic F ι ν S` with `torus_S ≫ l_S`. Since real part commutes with pullback
   by `parameterRealPart_pullback`, `realExponent S z` is `Re(z|_T)` for this restriction.
4. `slope_realPart_le` applied to `λ` bounds the real-part term. Applied to `iλ`, it bounds the
   second term, because the slope and the restrictions are `ℂ`-linear:
   `[s(iλ)]_R|_T = i([sλ]_R|_T)` and `(iλ)|_T = i(λ|_T)`. Adding the two inequalities and
   using step 2 gives `‖e0([sλ]_R|_T)‖² ≤ ‖e0(λ|_T)‖²`. Since both norms are nonnegative,
   `sq_le_sq₀` gives the claim.
