# Proof of the sign of the adjoint determinant on Iwasawa factors

`iwasawaDeterminantSign : IwasawaDeterminantSignStatement.{u}` proves the
statement of `IwasawaDeterminantSignStatement`: for a nonarchimedean local
field `F`, cocharacters `χ, χ'` of `G` with `χ' = ν ≫ iP` factoring through
`P(χ)`, a subgroup `K ⊆ G(F)` in integral adjoint position with `χ'`
(`AdjointIntegralPosition K χ'`), and a factorization `n = u · iZ(x) · k` of
`n ∈ U(χ')(F)` with `u ∈ U(χ)(F)`, `x ∈ Z(F)`, `k ∈ K`, the determinant
`δ(x) = det(Ad(x) | Lie U(χ))` has `|δ(x)|_F ≤ 1`.

The argument is the highest-weight-vector argument of Arthur (*The characters
of discrete series as orbital integrals*, Invent. Math. 32 (1976), proof of
Lemma 3.6), with the representation `⋀^{dim U} Ad` and the top exterior power of
`Lie U(χ)` as vector, and with an integral matrix in place of a `K`-invariant
norm.

## Auxiliary declarations

- `valuation_le_one_of_mulVec_eq_smul`: if a matrix `M` with entries in the
  valuation ring of `v` satisfies `M x = c x` for a nonzero vector `x`, then
  `v c ≤ 1` (compare `c x_i` with `(M x)_i` at an index `i` maximizing `v(x_i)`).
- `exteriorGL_apply_mem`: the exterior matrices `⋀^d g` of a matrix `g` with
  entries in a subring `S` have entries in `S` (they are `d × d` minors of `g`,
  `Chevalley.exteriorGL_apply`).
- `weightMatrix_exteriorRepresentation`: the weight matrix of `ψ` in an
  exterior power `⋀^d ρ` is `⋀^d` of the weight matrix of `ψ` in `ρ`.
- `weightProjector_exteriorRepresentation_mem`: if every weight projector of
  `ψ` in `ρ` has entries in a subring `O` of the field `F`, so does every weight
  projector of `ψ` in `⋀^d ρ`. The weight matrix of `ψ` in `ρ` is
  `Σ_a E_a T^a`, so its entries lie in the image of `O[T, T⁻¹]` in
  `F[T, T⁻¹]`, a subring; its minors lie there too, and the coefficients of
  elements of that image lie in `O`.
- `rationalPointMatrix ρ : G(F) →* Matrix n n F`: the matrix of a rational
  point in the representation `ρ`, through `AffineWeil.sectionsCoeffEquiv`;
  `rationalPointMatrix_apply` unfolds it.
- `affinePointsEquiv_sectionsCoeffEquiv_character`: a character takes the same
  value at a rational point and at its self-coefficient affine point.
- `rationalPointMatrix_mulVec_parabolic`: for `p ∈ P(F)`,
  `⋀^d Ad(iP p) e = δ_P(p) e`, where `e` is the determinant vector of `Lie U`
  and `δ_P = adjointDeterminantCharacter hP hU c`
  (`adjointExteriorCoordinates_character_action`).
- `rationalPointMatrix_mulVec_unipotent`: for `u ∈ U(χ)(F)`,
  `⋀^d Ad(u) e = e`.
- `rationalPointMatrix_mulVec_centralizer`: for `x ∈ Z(F)`,
  `⋀^d Ad(iZ x) e = δ(x) e` (`adjointDeterminantCentralizerRestriction`).
- `rationalPointMatrix_adjointExterior_mem`: if `Ad(g)` has entries in `𝒪[F]`,
  so does `⋀^d Ad(g)`.

## Proof

Write `ρ = ⋀^d Ad` and `e` for the determinant vector of `Lie U(χ)`, which is
nonzero (`adjointExteriorCoordinates_ne_zero`, `iU` being a monomorphism).

1. *Unipotent points of `U(χ)` fix `e`.* Such a point `u` lies in `P(χ)(F)`,
   so `ρ(u) e = δ_P(u') e` for its preimage `u'` in `P`. Lifting `χ` to `P`
   (`cocharacterToParabolic`), `e` lies in one weight space `w₀` of `ρ ∘ χ`
   (`exists_weightProjector_mulVec_adjointExteriorCoordinates`), so
   `E_{w₀} e = e`. Since `E_{w₀} ρ(u) E_{w₀} = E_{w₀}`
   (`MatrixRepresentation.weightProjector_mul_affineMatrix_mul_of_mem_unipotent`),
   `δ_P(u') e = E_{w₀} ρ(u) E_{w₀} e = e`.
2. *The weight of `e` for `χ'`.* As `χ' = ν ≫ iP`, the same lemma gives `w`
   with `E_w e = e`, `E_w` the weight projector of `ρ ∘ χ'`, and
   `E_w ρ(n⁻¹) E_w = E_w` because `n⁻¹ ∈ U(χ')(F)`.
3. *The eigenvalue equation.* From `n = u · iZ(x) · k`,
   `k⁻¹ = n⁻¹ · u · iZ(x)`, so by step 1 and
   `rationalPointMatrix_mulVec_centralizer`,
   `E_w ρ(k⁻¹) e = δ(x) · E_w ρ(n⁻¹) E_w e = δ(x) · e`.
4. *Integrality.* The matrix `E_w ρ(k⁻¹)` has entries in `𝒪[F]`: `E_w` by
   `weightProjector_exteriorRepresentation_mem` from the projector part of
   `AdjointIntegralPosition`, and `ρ(k⁻¹)` by
   `rationalPointMatrix_adjointExterior_mem` from its `K` part (`k⁻¹ ∈ K`).
5. `valuation_le_one_of_mulVec_eq_smul` gives `v(δ(x)) ≤ 1` for the valuation
   of `F`, and `LocalField.residueNormalizedAbsoluteValue_le_of_vle` turns this
   into `|δ(x)|_F ≤ |1|_F = 1`.
