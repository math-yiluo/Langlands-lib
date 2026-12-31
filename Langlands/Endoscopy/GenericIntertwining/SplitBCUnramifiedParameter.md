# Unramified parameters of the standard Levi subgroups of `Sp_{2n}` and `SO_{2n+1}`

Module `Langlands.Endoscopy.GenericIntertwining.SplitBCUnramifiedParameter`, namespace
`Langlands.Endoscopy.SplitBC`. The module contains definitions and three small lemmas about them.
It builds, from a Satake parameter `t ∈ (ℂˣ)^n`, the weight spaces of the unramified L-parameter
of a standard Levi subgroup `M_c` of `G_n = SplitBC.points b n F` (`b = .sp` for `Sp_{2n}`,
`b = .oddSO` for `SO_{2n+1}`) over a `p`-adic field `F`. These weight spaces are the arguments of
`ArthurNormalization.BlockPairs` for the Levi datum `BC.level b c`, so the normalizing factors of
`ArthurNormalization.normalizingFactor` can be evaluated at an unramified representation.

## Source

- J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
  groups*, AMS Colloquium Publications 61 (2013), §2.3: the normalizing factors
  `r_{P'|P}(λ, φ)` of (2.3.1)–(2.3.3), pp. 79–80, built from the L-parameter `φ` of the Levi
  representation, and their use at the unramified places in the proof of Proposition 2.3.1,
  p. 85.
- The L-parameter of an unramified representation of `GL_m` with Satake parameter
  `(t_1, …, t_m)` is `⊕_j unr(t_j)`, trivial on `SL₂`, where `unr(z)` is the unramified
  character of `W_F` sending a geometric Frobenius to `z`. This is the usual normalization of the
  unramified local Langlands correspondence, under which `L(s, unr(z)) = (1 - z q^{-s})⁻¹`.

## Definitions

- `unramifiedWeilCharacter F z : ClassicalReflection.Tower.base F →ₜ* ℂˣ` is
  `Weil.Local.unramifiedCharacter (CommonClosureSpectral.baseDegree F E₀) z`, i.e.
  `w ↦ z^{deg w}`, where `E₀ = NonabelianSystem.DeligneHenniart.baseExtension F` is the base field
  as the bottom intermediate field of its closure and `ClassicalReflection.Tower.base F` is the
  model `weilSubgroup F E₀` of `W_F` on which the classical L-parameters of the Library are
  defined. The degree is the actual base degree `Weil.Local.localDegree F`.
- `unramifiedDiagonalHom F z` (for `z : Fin d → ℂˣ`) is the homomorphism
  `(w, x) ↦ diag(unr(z_1)(w), …, unr(z_d)(w))` of `W_F × SL₂` into `GL_d(ℂ)`, built with
  `GeneralLinear.Iwasawa.diagonalUnits` and `weilProj`. It does not depend on `x ∈ SL₂`.
- `unramifiedDiagonalRep F z : LRep nonarchimedean (ClassicalReflection.Tower.base F) d` packages
  it with the proof `isL_unramifiedDiagonalHom`.
- `unramifiedWeightEigenvalues b c t χ : List ℂˣ`, for cuts `c : EvenOrthogonal.Cuts n` and a weight
  `χ : Weight n`, is the list of
  1. `t_i` for the `i : Fin n`, in increasing order, with `restrict (BC.level b c) (axis i) = χ`;
  2. then `t_i⁻¹` for the `i`, in increasing order, with `restrict (BC.level b c) (-axis i) = χ`;
  3. then one entry `1` when `b = .sp` and `χ = 0`.

  The weights `±axis i` (and `0` for `b = .sp`) are the weights of the standard representation of
  the dual group, `Sp_{2n}(ℂ)` for `SO_{2n+1}` and `SO_{2n+1}(ℂ)` for `Sp_{2n}`; the latter has a
  zero weight. The eigenvalue of the Satake element `diag(t_1, …, t_n, (1), t_n⁻¹, …, t_1⁻¹)` on
  the line of weight `axis i` is `t_i`, on that of `-axis i` it is `t_i⁻¹`, and on the zero line it
  is `1`. So the list gives the eigenvalues of the Satake element on the sum of the lines whose
  weight restricts to `χ` on the centre of the dual Levi subgroup.
- `unramifiedLeviParameter F b c t : Weight n → Σ d, LRep nonarchimedean (Tower.base F) d` sends
  `χ` to `unramifiedDiagonalRep` of the list `unramifiedWeightEigenvalues b c t χ` (of length `d`).

For a general linear block of `M_c` with coordinates `i` in `[c.start k, k)`, the weight
`restrict (axis i)` gives `⊕_{j ∈ block} unr(t_j)`, the L-parameter of the unramified
representation of that `GL` factor with Satake parameter `(t_j)_j`; its negative gives the dual.
The zero weight gives `⊕_{j ≥ c.last} unr(t_j)` followed by `⊕_{j ≥ c.last} unr(t_j⁻¹)`, with one
more trivial line for `Sp_{2n}`: the parameter of the unramified representation of the classical
factor of `M_c`. This is the arrangement of weight spaces used by
`SplitBC.IsTemperedLeviParameter`.

## Lemmas

- `unramifiedWeilCharacter_degree_one`: if `Weil.Local.localDegree F w = ofAdd 1`, then
  `unramifiedWeilCharacter F z w = z`. It is `Weil.Local.unramifiedCharacter_degree_one`. The
  geometric Frobenius `Weil.Local.localGeometricFrobenius F` has degree `1`
  (`Weil.Local.localGeometricFrobenius_degree`).
- `unramifiedDiagonalHom_apply`: the matrix of `unramifiedDiagonalHom F z (w, x)` is
  `Matrix.diagonal (fun i => unr(z_i)(w))` (by `rfl`).
- `isL_unramifiedDiagonalHom`: the diagonal homomorphism is an L-homomorphism in the sense of
  `IsL`. Its values are semisimple because diagonal matrices are
  (`BaseChange.isSemisimple_toLin'_diagonal`); it is continuous because each `unr(z_i)` is and
  `GeneralLinear.continuous_diagonalUnits`; and on `SL₂` its matrix entries are the constant
  polynomials of the identity matrix.
