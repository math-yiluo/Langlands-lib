# Regular semisimple Harris points are regular in the norm-one Lie group

Let `G` be the real points of the unitary group of the Harris data `D`, `G₁` its norm-one
subgroup with the Lie group structure of its matrix realization, and `𝔤` the tangent Lie algebra
of `G₁` at the identity. Harish-Chandra's regular set in `G₁` consists of the points `x` at which
the generalized `1`-eigenspace of the tangent adjoint action `Ad(x)` on `𝔤` has the least possible
dimension (`IsHarishChandraRegular`; Knapp (1986), §X.5). This
module shows that the norm-one representative `normalized σ γ` of a point `γ` that is regular
semisimple in the sense of `IsRegularSemisimple D C` (at every real place, the characteristic
polynomial of the matrix of `γ` has distinct roots) lies in this regular set:
`isHarishChandraRegular_normalized`.

## Linear algebra

In the namespace `Langlands.HarmonicAnalysis.UnitConjugation`:

- `maxGenEigenspace_conj_one_eq`: in an algebra `A` over a field `K`, for mutually inverse `a`
  and `b`, the generalized `1`-eigenspace of the conjugation `X ↦ a X b` equals the generalized
  `0`-eigenspace of `ad a = adjointEndomorphism K a`. The proof writes conjugation minus the
  identity as `R_b ∘ ad a`, where `R_b` is right multiplication by `b`; the two factors commute
  and every power of `R_b` is injective, so `(R_b ∘ ad a)^k X = 0` exactly when
  `(ad a)^k X = 0`.
- `natTrailingDegree_charpoly_adjointEndomorphism_smul`: for `c ≠ 0`, the multiplicity of the
  eigenvalue `0` of `ad (c • X)` (the trailing degree of its characteristic polynomial) equals that
  of `ad X`, since `ad (c • X) = c • ad X` has the same generalized kernel.
- `natTrailingDegree_charpoly_adjointEndomorphism_of_nodup`: over an algebraically closed field,
  if the characteristic polynomial of `g ∈ GL_n` has distinct roots, then the eigenvalue `0` of
  `ad g` on `M_n` has multiplicity `n`. The proof uses that the Weyl discriminant
  `weylDiscriminant g` is nonzero (`det_ordinaryWeylDifferential`), so the coefficient
  `adjointEta` of the characteristic polynomial of `ad g` computed by `adjointEta_generalLinear_eq`
  is nonzero; hence `g` lies in `regularSet` and the multiplicity is the rank of `M_n`, which is
  `n` (`lieAlgebraRank_generalLinear`).

## The norm-one group

In the namespace `Langlands.Shimura.KottwitzReal`:

- `adjointGeneralizedFixedDimension_normOne`: for `x ∈ G₁`, the dimension
  `adjointGeneralizedFixedDimension` of the generalized `1`-eigenspace of the tangent adjoint
  action equals the multiplicity of the eigenvalue `0` of `ad u` on `∏_τ M_n(ℂ)`, where
  `u = normOneMatrixRealization D C x` is the tuple of complex matrices of `x`. The proof
  extends scalars to `ℂ` (the dimension of a generalized eigenspace is the root multiplicity of
  the eigenvalue in the characteristic polynomial, which is unchanged by base change), transports
  along the complex Lie algebra isomorphism `normOneComplexTangentEquiv : ℂ ⊗_ℝ 𝔤 ≃ ∏_τ M_n(ℂ)`,
  under which the complexified adjoint action of `x` becomes conjugation by `u`
  (`normOneComplexTangentEquiv_conjugation`), and applies `maxGenEigenspace_conj_one_eq` with
  `a = u`, `b = u⁻¹`.
- `natTrailingDegree_adjoint_normalized`: for `γ` regular semisimple in `G`, this multiplicity for
  `normalized σ γ` is `lieAlgebraRank ℂ (∏_τ M_n(ℂ))`. The multiplicity of `0` for `ad` on a finite
  product is the sum over the factors (`adjointZeroMultiplicity_pi`), the rank of the product is
  the sum of the ranks `n` (`regularMatrixProduct`), and at each place `τ` the matrix of
  `normalized σ γ` is a nonzero real multiple of the matrix of `γ`
  (`pointMatrices_normalized`), whose characteristic polynomial has distinct roots.
- `isHarishChandraRegular_normalized`: for `γ` regular semisimple in `G`, the point
  `normalized σ γ` is regular in the sense of Harish-Chandra in `G₁`. Its generalized fixed
  dimension equals the rank, and the rank bounds the multiplicity at every point
  (`lieAlgebraRank_le`), hence the generalized fixed dimension at every point of `G₁`.

## Sources

Harish-Chandra's regular set, the points where the coefficient of `t^l` in
`det(t + 1 - Ad(x))` does not vanish (`l` the rank), is described in A. W. Knapp,
*Representation Theory of Semisimple Groups: An Overview Based on Examples*, Princeton University
Press (1986), §X.5. The proofs here are direct computations with characteristic polynomials and
generalized eigenspaces; they follow no particular source.
