# Borel intertwining integrals under diagonal elements of the cover

Module `Langlands.Covering.GenuineBorelIntertwiningTorus`, namespace
`Langlands.Covering.GenuineAutomorphic`.

The Borel intertwining integral `borelIntertwiningIntegral U μ w f g` of
`GenuineBorelConstantTerm.lean` integrates `Y ↦ f(s(P_w)⁻¹ ñ(Y) g)` over the coordinates `Y` of
`N_w = N ∩ P_w N⁻ P_w⁻¹`, the minus pattern `weylMinusPattern w⁻¹`. This module computes how the
integral changes when `g` is multiplied on the left by an element `m` of the cover lying over a
diagonal matrix `diag(t)` with idele entries. If `f(s(P_w)⁻¹ m s(P_w) e) = c f(e)` for every `e`,
then `I_w f (m g) = c · ∏_{(i,j)} |t_i| / |t_j| · I_w f (g)`, the product over the coordinates
`(i, j)` of `N_w`. The factor is the Jacobian of the change of variables `n ↦ m⁻¹ n m` on
`N_w(𝔸_K)`. The result holds for every Weyl element `w` and every point, with no integrability
hypothesis: where the integrand is not integrable, both sides are `0`.

## Setting

- `p : E →* GL_r(𝔸_K)` has central kernel killed by a positive integer `n`, and
  `s : GL_r(K) →* E` lifts the rational embedding (a `UnipotentLiftFamily p s` is given).
- `l` is a homomorphic lift of the adelic upper unitriangular group. The general conjugation
  lemma only needs `p (l x) = x` for all `x`. The integral formula needs `l` to be compatible with
  the block lifts of `U` (`IsCompatibleBorelLift U l`), which gives `p (l x) = x` by
  `IsCompatibleBorelLift.proj_apply`.
- `μ` is a σ-finite additive Haar measure on `𝔸_K` with the Borel σ-algebra.
- `t : Fin r → 𝔸_K^×` is a family of ideles, `D = diag(t)` is
  `GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t`, and `m : E` satisfies `p m = D`.
  `|·|` is the idelic absolute value `IdeleAbsoluteValue.full K`.

## Definitions

- `patternDiagonalConj P hP t`: for any commutative ring `R`, a transitive pattern `P` and
  `t : Fin r → Rˣ`, the endomorphism `a ↦ D⁻¹ a D` of the pattern subgroup
  `unitriangularPattern P hP`, where `D = diag(t)`.

## Results

- `diagonalMatrixUnits_inv_conj_apply`: the `(i, j)` entry of `D⁻¹ g D` is `t_i⁻¹ g_{ij} t_j`.
- `patternDiagonalConj_val`: the underlying matrix of `patternDiagonalConj P hP t a` is
  `D⁻¹ a D`.
- `unitriangularPatternEquiv_patternDiagonalConj`: in the pattern coordinates
  `unitriangularPatternEquiv P hP`, conjugation by `D` multiplies the coordinate at `(i, j)` by
  `t_i⁻¹ t_j`.
- `map_idele_mul_left`: for an additive Haar measure `μ` on `𝔸_K` and an idele `c`, the image of
  `μ` under `y ↦ c y` is `|c|⁻¹ μ`.
- `integral_pi_idele_mul`: for a finite index type `ι`, ideles `c_i` and any `F`,
  `∫ F(c ⊙ X) d(μ^ι)(X) = ∏_i |c_i|⁻¹ · ∫ F(X) d(μ^ι)(X)`, where `c ⊙ X` is the coordinatewise
  product.
- `lift_patternDiagonalConj`: if `p` has central kernel killed by `n > 0`, `p (l x) = x` for all
  `x` and `p m = D`, then `m⁻¹ l(a) m = l(D⁻¹ a D)` for every `a` in a transitive pattern
  subgroup.
- `borelIntertwiningIntegral_diagonal_mul`: under the hypotheses of the setting, if
  `f (σ⁻¹ * m * σ * e) = c * f e` for every `e`, where `σ = s (permGL K w)`, then
  `borelIntertwiningIntegral U μ w f (m * g)` equals `c` times the product of
  `|t_i| / |t_j|` over `(i, j)` in `UnitriangularPatternEntry (weylMinusPattern w⁻¹)`, times
  `borelIntertwiningIntegral U μ w f g`.

## Proofs

**Haar scaling.** Left multiplication by an idele `c` is a continuous additive automorphism of
`𝔸_K` (`ContinuousAddEquiv.mulLeft`). Mathlib's `addEquivAddHaarChar_smul_map` says that its
Haar character, times the image of `μ`, is `μ`. The Haar character of multiplication by `c` is the
idelic absolute value `|c|`
(`RankinSelbergGlobal.AdelicDiagonalUnipotentModulus.addEquivAddHaarChar_mulLeft_eq_full`; the
compactness of `𝔸_K / K` needed there is `compactSpace_adeleQuotient`). This gives
`map_idele_mul_left`. For the product measure, `Measure.pi_map_pi` identifies the image of `μ^ι`
under coordinatewise multiplication with the product of the images `|c_i|⁻¹ μ`, which is
`∏_i |c_i|⁻¹ · μ^ι` by `Measure.pi_eq`. The map is a homeomorphism, so the integral transforms
by `MeasurableEmbedding.integral_map` without any integrability hypothesis, and
`integral_smul_nnreal_measure` pulls out the constant.

**Conjugating the lift.** The maps `a ↦ m⁻¹ l(a) m` and `a ↦ l(D⁻¹ a D)` are homomorphisms from
the pattern subgroup to `E`, and both lie over `a ↦ D⁻¹ a D`. Since `n` is a unit in `𝔸_K`, the
`n`-th power map of the pattern subgroup is surjective (`pattern_pow_surjective`), and two such
homomorphisms with the same projection are equal (`hom_eq_of_pow_surjective`). The argument is the
one of `borelLift_weylPlus_conjugate`.

**The integral.** By `borelIntertwiningIntegral_eq_pattern`, `I_w f (g)` is the integral over the
pattern coordinates `X` of `F(X) = f(σ⁻¹ l(a(X)) g)`, where `a(X)` is the element of the minus
pattern group of `w⁻¹` with coordinates `X`. Write `l(a) m = m · m⁻¹ l(a) m = m l(D⁻¹ a D)`. Then
`f(σ⁻¹ l(a) m g) = f(σ⁻¹ m σ · σ⁻¹ l(D⁻¹ a D) g) = c f(σ⁻¹ l(D⁻¹ a D) g)`. The coordinates of
`D⁻¹ a(X) D` are `c'_{ij} X_{ij}` with `c'_{ij} = t_i⁻¹ t_j`, so the integrand at `m g` is
`X ↦ c F(c' ⊙ X)`. Pulling out `c` (`integral_const_mul`) and applying `integral_pi_idele_mul`
gives the factor `∏ |c'_{ij}|⁻¹ = ∏ |t_i| / |t_j|`.

## Relation to the source

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), Proposition II.1.2,
printed p. 110, state that `I_w(f₀)(g) = ∫_{N_w(𝔸)} f₀(w⁻¹ n g) dn` maps `𝓕(ω)` to `𝓕(ʷω)`.
The torus part of that claim is the substitution `n ↦ t n t⁻¹` in `N_w(𝔸)`, whose Jacobian is
`∏_{N_w} |t_i / t_j|`. This module proves that substitution on the cover, for a lift `m` of a
diagonal element and any `f` with the stated law under `s(P_w)⁻¹ m s(P_w)`. It does not identify
`s(P_w)⁻¹ m s(P_w)` with a lift of the diagonal matrix `w⁻¹ t w`, nor compare the factor with the
modulus characters `δ^{1/2}(t)` and `δ^{1/2}(w⁻¹ t w)`.

[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
