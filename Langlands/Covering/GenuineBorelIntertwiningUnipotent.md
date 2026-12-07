# Left invariance of Borel intertwining integrals under the unipotent radical

Module `Langlands.Covering.GenuineBorelIntertwiningUnipotent`, namespace
`Langlands.Covering.GenuineAutomorphic`.

The Borel intertwining integral `borelIntertwiningIntegral U μ w f g` of
`GenuineBorelConstantTerm.lean` integrates `Y ↦ f(s(P_w)⁻¹ ñ(Y) g)` over the coordinates `Y` of
`N_w = N ∩ P_w N⁻ P_w⁻¹`, the minus pattern `weylMinusPattern w⁻¹`. This module proves that
the integral is left invariant under the adelic upper unitriangular group `N(𝔸_K)` whenever `f`
is. This is the unipotent half of the statement that `I_w` maps functions induced from `ω` to
functions induced from `ʷω`. The result holds for every Weyl element `w` and every point. It
needs no integrability hypothesis: where the integrand is not integrable, both sides are `0`.

## Setting

- `p : E →* GL_r(𝔸_K)` has central kernel killed by a positive integer `n`, and
  `s : GL_r(K) →* E` lifts the rational embedding (a `UnipotentLiftFamily p s` is given).
- `l` is a homomorphic lift of the adelic upper unitriangular group that is compatible with the
  block lifts of `U` (`IsCompatibleBorelLift U l`). When `p` is surjective, the canonical
  splitting `borelUnipotentSplitting` is one (`isCompatibleBorelLift_splitting`).
- `μ` is a σ-finite additive Haar measure on `𝔸_K` with the Borel σ-algebra. The Haar property
  supplies a set of finite positive measure, which the change of variables below needs.

## Definitions

These are stated for any commutative topological ring `R` and permutation `w`. The groups are
the pattern subgroups `FullUpper R r` (all upper unitriangular matrices), `WeylPlus R w`
(positions `i < j` with `w i < w j`) and `WeylMinus R w` (positions `i < j` with `w j < w i`).
`borelWeylFactorizationHomeomorph w` writes every upper unitriangular matrix uniquely as `β a`
with `β` in `WeylPlus R w` and `a` in `WeylMinus R w`.

- `weylMinusRightMulCocycle w x a` and `weylMinusRightMul w x a`: for `x` in `FullUpper R r` and
  `a` in `WeylMinus R w`, the plus factor `β` and the minus factor `a'` of `a x = β a'`. The map
  `a ↦ a'` is the right action of `N` on the coset space `N'_w \ N ≅ N_w`, where `N'_w` is the
  plus group.
- `weylMinusRightMulHomeomorph w x`: this action as a homeomorphism, whose inverse is the
  action of `x⁻¹`.

## Results

- `weylPlusInclusion_cocycle_mul`: `β · a' = a x` in `FullUpper R r`.
- `borelWeylFactorizationHomeomorph_symm_mul`: in plus–minus coordinates, right multiplication
  by `x` is the skew product `(b, a) ↦ (b β(a), a')`.
- `weylMinusRightMul_inv_apply`, `continuous_weylMinusRightMul`: the action of `x⁻¹` undoes that
  of `x`, and the action is continuous.
- `measurePreserving_weylMinusRightMul`: for a σ-finite additive Haar measure `μ` on `𝔸_K`, the
  action `a ↦ a'` preserves the entry measure
  `patternAdeleMeasure K (weylMinusPattern w) (weylMinusTransitive w) μ`, the product of copies of
  `μ` on the entries of the minus pattern.
- `lift_mul_eq_of_isCompatibleBorelLift`: if `f` is left invariant under every block lift
  `U.lift h y`, it is left invariant under `l(x)` for every upper unitriangular `x`. The proof
  writes `x` as the product of its column matrices (`borelColumn_product`), and the lift of each
  column is a block lift of `U`.
- `borelIntertwiningIntegral_lift_mul`: under the hypotheses of the setting, if
  `f (l x * e) = f e` for all `x` and `e`, then
  `borelIntertwiningIntegral U μ w f (l x * g) = borelIntertwiningIntegral U μ w f g`.
- `borelIntertwiningIntegral_unipotentLift_mul`: if `f` is left invariant under the block lifts
  of `U`, then so is `I_w f`:
  `borelIntertwiningIntegral U μ w f (U.lift h y * g) = borelIntertwiningIntegral U μ w f g`.
  This is the second condition of `IsBorelInducedLaw` for `I_w f`.
- `borelIntertwiningIntegral_unipotentLift_mul_of_surjective`: the same for surjective `p`, with
  the canonical splitting as the compatible lift.

## Proofs

**Measure preservation.** Write `ν_P`, `ν_Q` and `ν_T` for the entry measures of the plus,
minus and full pattern groups. By `measurePreserving_borelWeylFactorization`, the factorization
`Φ(b, a) = b a` carries `ν_P × ν_Q` to `ν_T`. Right translation by `x` preserves `ν_T`
(`patternAdeleMeasure_isMulRightInvariant`). So `Ψ = Φ⁻¹ ∘ (· x) ∘ Φ` preserves `ν_P × ν_Q`, and
`Ψ(b, a) = (b β(a), a')`. Choose a compact neighbourhood `D₀` of `0` in `𝔸_K`, let `D` be a
measurable hull of it, and let `C` be the set of plus elements whose entries all lie in `D`. Then
`0 < ν_P(C) < ∞`. For a measurable set `B` of minus elements, slice `Ψ⁻¹(C × B)` over the minus
coordinate (`Measure.prod_apply_symm`). The slice over `a` is empty unless `a' ∈ B`. Otherwise it
is the right translate of `C` by `β(a)⁻¹`, of measure `ν_P(C)` by right invariance of `ν_P`. Hence
`ν_P(C) ν_Q(B) = ν_P(C) ν_Q({a | a' ∈ B})`. Cancelling `ν_P(C)` gives the claim.

**Invariance of the integral.** By `borelIntertwiningIntegral_eq_pattern`, `I_w f (g)` is the
integral of `a ↦ f(s(P_w)⁻¹ l(a) g)` over the minus group of `w⁻¹` for its entry measure. For
`a x = β a'`, `borelLift_weylPlus_conjugate` moves the plus factor past the Weyl element:
`s(P_w)⁻¹ l(β) s(P_w) = l(P_w⁻¹ β P_w)`. Here `P_w⁻¹ = P_{w⁻¹}` (`permGL_eq_permutation` and
multiplicativity of `permutation`), and `P_w⁻¹ β P_w` is upper unitriangular. Since `f` is left
invariant under `l`,
`f(s(P_w)⁻¹ l(a) l(x) g) = f(l(P_w⁻¹ β P_w) s(P_w)⁻¹ l(a') g) = f(s(P_w)⁻¹ l(a') g)`.
The integrand at `l(x) g` is therefore the integrand at `g` composed with the measure-preserving
homeomorphism `a ↦ a'`. Bochner's integral does not change under this composition
(`MeasurePreserving.integral_comp`), with or without integrability.

## Relation to the source

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), Proposition II.1.2,
printed p. 110, define `I_w(f₀)(g) = ∫_{N_w(𝔸)} f₀(w⁻¹ n g) dn` as a map from `𝓕(ω)` to
`𝓕(ʷω)`. In its proof they factor the integral over `N` into the parts `N_w` and `N'_w`, and use
that `f₀` is left invariant under `N'_w`. This module proves the left `N(𝔸)`-invariance of
`I_w f` on the cover, which is part of the claim that `I_w f` lies in `𝓕(ʷω)`. It does not
prove the transformation law under the torus, nor smoothness or finite level.

[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
