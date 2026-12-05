# Separation of bi-invariant functions by spherical sections on products

The module `Langlands.BaseChange.SphericalSeparation` proves that the normalized spherical sections
of the unramified principal series separate the continuous, compactly supported, bi-invariant
functions on `GL_{r+1}` of a `p`-adic field, and on finite products of such groups. It also proves
two evaluation formulas used with the separation: the value of the spherical section on an
upper triangular matrix, and a finite-sum formula for integrals of functions on the cosets of an
open subgroup.

## The separation property

`SphericalSeparation μ K Φ`: let `G` be a topological group with a measure `μ`, `K ⊆ G` a set and
`Φ : Z → G → ℂ` a family of weights. The weights separate for `μ` and `K` when every continuous,
compactly supported `h : G → ℂ` that is invariant under left and right translation by `K`, and
whose integrals `∫ h · Φ z dμ` all vanish, is zero.

- `SphericalSeparation.of_equiv`: transport along an isomorphism of topological groups
  `e : G ≃ₜ* G'` (Borel σ-algebras on both sides), with `e_* μ = μ'`, `e⁻¹(K') = K`, and an
  equivalence `eZ : Z ≃ Z'` of the parameters with `Φ' (eZ z) (e g) = Φ z g`. Proof: compose `h'`
  with `e`, check the invariance and the integrals (change of variables along the measurable
  equivalence of `e`), and apply the separation on `G`.
- `SphericalSeparation.of_subsingleton`: on a trivial group with a probability measure, the
  constant weight `1` separates, provided the parameter type is nonempty.
- `SphericalSeparation.prod`: let `G` and `G₁` be Hausdorff, second countable topological groups
  with σ-finite Borel measures that are finite on compact sets. Let `K₀` be open with `1 ∈ K₀`
  and `1 ∈ K₁`, and let the weights be continuous. If `Φ₀` separates on `G` and `Φ₁` on `G₁`, then
  `(z₀, z₁) ↦ Φ₀ z₀ (g₀) · Φ₁ z₁ (g₁)` separates on `G × G₁` for `μ₀ × μ₁` and `K₀ × K₁`.
  Proof: fix `g₀`. The slice `g₁ ↦ h (g₀, g₁)` is continuous, compactly supported and
  bi-`K₁`-invariant. Its integral against `Φ₁ z₁` is a function `H` of `g₀`. `H` is bi-`K₀`-invariant
  and supported in the projection of the support of `h`, and it is locally constant because `K₀`
  is an open neighbourhood of `1` (`Langlands.RankinSelberg.isLocallyConstant_of_mul_right_invariant`),
  hence continuous. By Fubini (`integral_prod`) its integral against `Φ₀ z₀` is the integral of
  `h` against the product weight, which vanishes. So `H = 0`, the slice integrals vanish for all
  `z₁`, every slice is zero, and `h = 0`.
- `SphericalSeparation.pi`: the same for finite products `Π_{i < m} G i` with the product measure
  `Measure.pi μ`, the box `Π K i` and the weights `∏ i, Φ i (z i) (g i)`, when each `K i` is open
  and contains `1`. Proof by induction on `m`: for `m = 0` the product is a point with the Dirac
  probability measure (`of_subsingleton`). For `m + 1`, apply `prod` to the factor `0` and the
  product of the remaining factors, then transport along `finSuccPiEquiv`, which carries the
  binary product measure to `Measure.pi` (`map_finSuccPiEquiv_prod_pi`, module
  `Langlands.TraceFormula.PiTwistedOrbitalProduct`), with `Fin.consEquiv` on the parameters.

## The general linear group

Let `F` be a `p`-adic field (`PadicField`) with its canonical topology, `GL_{r+1}(F)` with the
induced topology and Borel σ-algebra, `sphericalHaar F r` the Haar measure giving
`GL_{r+1}(O_F)` volume one, and `sphericalOpenSubgroup F r = GL_{r+1}(O_F)`. For
`z : Fin (r + 1) → ℂˣ`, `sphericalPrincipalSeriesSection F z` is the right
`GL_{r+1}(O_F)`-invariant function of the normalized principal series induced from the unramified
characters with uniformizer values `z_k`, with value `1` at the identity
(module `Langlands.BaseChange.SatakePrincipalSeriesSection`).

- `sphericalSeparation_generalLinear`: the sections `sphericalPrincipalSeriesSection F z`, for
  all `z`, separate on `GL_{r+1}(F)` for `sphericalHaar F r` and `GL_{r+1}(O_F)`. Proof: such an
  `h` is locally constant and compactly supported, so it is an element `f` of the spherical
  Hecke algebra. Every Satake character of that algebra comes from some tuple `z`
  (`Eigenvalues.ofTuple_surjective`). Its value at `f` is `∫ f · Φ_z`
  (`satakeCharacter_eq_integral_sphericalPrincipalSeriesSection`), which is zero. The Satake
  characters separate the spherical Hecke algebra (the second part of `satakeCharacter`), so
  `f = 0`.
- `sphericalPrincipalSeriesSection_of_isUpperTriangular`: let `b ∈ GL_{r+1}(F)` be upper
  triangular with diagonal orders `ord(b_kk) = ν_k`, and let `q` be the residue cardinality.
  Then
  `sphericalPrincipalSeriesSection F z b = (√q)^(-ρ(ν)) · ∏_k z_k^(ν_k)`,
  where `ρ(ν) = Σ_{i<j} (ν_i - ν_j)` (`regularElementaryRho`). Proof: `b` lies in the upper Borel
  (`mem_parabolic_of_isUpperTriangular`), and its Levi projection is the diagonal of the units
  `b_kk`. `sphericalPrincipalSeriesSection_borel` gives the half modulus times the product of
  the characters at the diagonal entries. The modulus of the diagonal is `q^(-ρ(ν))`
  (`leviModulus_singletonLevi_of_ord`), whose square root is `(√q)^(-ρ(ν))`. The character with
  uniformizer value `z_k` takes the value `z_k^(ord b_kk)` (`character_apply`).
- `continuous_sphericalPrincipalSeriesSection`: the sections are continuous, being locally
  constant.

## Integrals of coset functions

`integral_cosetFunction_mul`: let `G` be a topological group with a left invariant Borel measure
`μ` and an open subgroup `J` with `μ(J) = 1`. Let `a : G ⧸ J →₀ ℚ` be a finitely supported
function on the left cosets and `φ : G → ℂ` right `J`-invariant. Then
`∫ a(gJ) · φ(g) dμ(g) = Σ_{q ∈ supp a} a(q) · φ(q̃)`,
where `q̃ = q.out` is any representative of `q`. Proof: the integrand is the finite sum over the
support of `a(q) φ(q̃)` times the indicator of the coset `q̃ J`, because `φ` is constant on each
coset. Each coset has measure `μ(J) = 1` by left invariance (`measure_preimage_mul`).
