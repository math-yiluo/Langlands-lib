# Twisting quasicharacters of the covered power center by Hecke characters of `det`

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationDeterminantTwist`
twists a quasicharacter `ω` of the covered power center `H̃_{n,𝔸} Z̃_𝔸` of a Kazhdan–Patterson
adelic cover of `GL_r` by a Hecke character `Ψ` composed with the determinant, and shows that the
twist keeps the properties used by Kazhdan and Patterson for their Eisenstein series and the
exceptional residue (Section II.1, pp. 107 and 113): continuity, the restriction `ε` to the coefficients
and triviality on the rational diagonal torus (`IsKPEisensteinCharacter`), a real exponent
(`IsKPEisensteinExponent`), and exceptionality (`IsKPAdelicExceptionalCharacter`).

Throughout, `D` is a restricted-product cocycle datum for the adelic cover of `GL_r` over a
number field `K`, `p = kpNumberFieldAdelicProjection D` the projection of the cover to
`GL_r(𝔸_K)`, and `M = kpPowerCenterPreimage D c` the preimage of the power-center image.

## Declarations

- `det_diagonalMatrixUnits`: over a commutative ring, the determinant of the invertible diagonal
  matrix `diagonalMatrixUnits R t` is `∏ k, t k`.
- `kpPowerCenterDeterminant D c : M →* Ideles K`: the idelic determinant `m ↦ det p(m)`;
  `kpPowerCenterDeterminant_apply` unfolds it, and `kpPowerCenterDeterminant_of_projection_eq`
  computes it as `∏ k, t k` when `p m` is the diagonal matrix with idele entries `t`.
- `kpPowerCenterDeterminantTwist D c Ψ ω`: the character `m ↦ ω(m) Ψ(det p(m))` of `M`, for a Hecke
  character `Ψ` of `K` (`Ψ.onIdeles` is `Ψ` on the ideles); `kpPowerCenterDeterminantTwist_apply`.
- `continuous_kpPowerCenterDeterminant`: for the topology of the adelic cover
  (`D.adelicTopology`), under the hypotheses that the lifted levels are open at almost all places
  and that the local projections are local homeomorphisms, the idelic determinant is continuous.
- `IsKPEisensteinCharacter.determinantTwist`: under the same hypotheses, if `σ` is a lift of the
  rational points (`p (σ γ) = AdelicGL.rational K r γ`) and `ω` satisfies
  `IsKPEisensteinCharacter D c σ ε ω`, then so does `kpPowerCenterDeterminantTwist D c Ψ ω`.
- `IsKPEisensteinExponent.determinantTwist`: if `ω` has real exponent `l` and
  `‖Ψ(x)‖ = ‖x‖^a` for every idele class `x`, then the twist has real exponent
  `fun i => l i + a`.
- `IsKPAdelicExceptionalCharacter.determinantTwist`: the twist of an exceptional `ω` is
  exceptional.

## Proofs

The determinant is a homomorphism, being the composite of the determinant of `GL_r(𝔸_K)`, the
projection `p` and the inclusion of `M`; its continuity is the continuity of `p`
(`kpNumberFieldAdelicProjection_continuous`) and of the determinant.

For `IsKPEisensteinCharacter`, the factor `Ψ(det p(m))` is continuous in `m`; it is `1` on the
coefficients because `p` is trivial on them (`kpNumberFieldAdelicProjection_inl`); and on an
element `m = σ(diag t)` with `t` rational, `p m` is the diagonal matrix with the rational entries
`t k` viewed as ideles, so `det p(m) = ∏ k, t k` is a principal idele and
`HeckeCharacter.onIdeles_diagonalUnits` gives `Ψ(det p(m)) = 1`.

For the exponent, if `p m = diag t` then `‖Ψ(det p(m))‖ = ‖∏ k, t k‖^a = ∏ k, ‖t k‖^a`, since the
idele norm is multiplicative and the norms are positive (`IdeleAbsoluteValue.full_pos`); this
multiplies `∏ i, ‖t i‖^{l i}` coordinatewise to `∏ i, ‖t i‖^{l i + a}`.

For exceptionality, with `m` over `diag(x at i, x⁻¹ at i + 1)` and `m'` over `diag(-1 at i)`,
`det p(m) = x x⁻¹ = 1`, so the determinant of `p(m^n [m, m']^{n(n-1)/2})` is `1` and the twist
agrees with `ω` on this element.

## Source

Kazhdan and Patterson, *Metaplectic forms*, introduce the inducing quasicharacters of the covered
power center in Section II.1, p. 107 (the restriction `ε` to the coefficients, triviality on the
rational points and the real exponent of the norm), define exceptionality on p. 113, and on
p. 114 alter an exceptional quasicharacter by a Grössencharakter composed with the determinant
and the projection to `GL_r(𝔸)` to make its restriction to the center unitary; this is the twist
`kpPowerCenterDeterminantTwist`. The module proves that the twist preserves the Eisenstein and
exceptional character conditions and gives the common shift of the real exponent when the Hecke
character has the stated norm; these preservation results are derived here. They support the
prescription of a finite-place component implicit in the deduction of Corollary II.2.6, p. 127.
