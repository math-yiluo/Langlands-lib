# Ambient Siegel chamber growth from a Levi Siegel bound

Module `Langlands.Global.AdelicLeviSiegelChamberGrowth`.

| Declaration | Kind |
| --- | --- |
| `exists_siegelTorus_lift_of_characterLog_eq_zero_of_setup` | theorem |
| `StandardParabolicFamily.simpleRelativeRoots_torus_eq` | theorem |
| `StandardParabolicFamily.exists_leviSplitDecomposition` | theorem |
| `StandardParabolicFamily.hasSiegelChamberGrowth_of_leviSiegelBound` | theorem |
| `LeviSiegelBoundChamberGrowthStatement` | definition (`Prop`) |
| `leviSiegelBoundChamberGrowth` | theorem, proves `LeviSiegelBoundChamberGrowthStatement` |

All declarations are proved, using only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Notation

`fam` is a compatible standard parabolic family of `G` over a number field `F`, with maximal
split torus `fam.T`. `(fam.T, fam.i, fam.ν, T₀, j)` is an algebraic Siegel setup of `G` with
positive torus `T₀⁺ = intrinsicSubgroup F T₀`, positive map `a_G = positiveMap`, Siegel modulus
`δ = siegelModulus` and simple-root logarithms `log|β(a)|`. For a standard index `J`,
`M = M_J`, `ι = map F M G (l ≫ p)`, and `(fam.T, fam.torus J, fam.ν, T₁, k)` is an algebraic
Siegel setup of `M` with positive map `b_M` and modulus `δ_M`. `δ_P^{1/2} = fam.halfModulus J`.
The positive split component of `P_J` (`fam.positiveSplitComponent J`) is the image of the
positive points of the split component `A_J` of `M`.

## The lift for an arbitrary Siegel setup

`exists_siegelTorus_lift_of_characterLog_eq_zero_of_setup`: for a connected reductive `H` and an
algebraic Siegel setup `(T, i, ν, T₀, j)` of `H`, every positive point `t` of `T` with
`ι_i(t) ∈ H(𝔸)¹` is `j(a)` for a positive point `a` of `T₀`. The proof is the one of the
Library's `StandardParabolicFamily.exists_siegelTorus_lift_of_characterLog_eq_zero` (module
`Langlands.Global.AdelicSiegelSplitRays`). That theorem is stated for the maximal split torus of a
family. Here the facts about the torus come from the setup itself. The positive product
factorization of `T` through `T₀` and the central factor `Z` of the setup
(`hasPositiveProductFactorization_of_surjective_product`) writes `t = j(a) z(c)`. The factor
`z(c)` is then a positive central point of norm one, and it is trivial by the split-component
decomposition `splitComponentNormOneDecomposition`.

## The simple roots of the Levi

`simpleRelativeRoots_torus_eq`: `simpleRelativeRoots (fam.torus J) fam.ν = J`. This is the
Levi torus statement of `standardLeviStandardFamilies`, after identifying the standard Levi
torus factor with `fam.torus J`.

## The decomposition

`exists_leviSplitDecomposition`: for every `a ∈ T₀⁺` there are `s ∈ T₀⁺`, `u` in the positive split
component of `P_J` and `b ∈ T₁⁺` such that

1. `p(u) = a_G(s)`;
2. `a_G(a) = a_G(s) · ι(b_M(b))`;
3. `log|α(b)| = log|α(a)|` for every `α ∈ J`;
4. `δ(a) = δ(s) · δ_M(b)`.

*Proof.* Let `t ∈ fam.T(𝔸)` be the positive torus point of `a` and `m' ∈ M(𝔸)` its image in
the Levi, so `ι(m') = a_G(a)`.

- Decompose `m' = z n` with `z` in the positive points of the split component `A_J`, and
  `n ∈ M(𝔸)¹`. This uses the decomposition `M(𝔸) = A_J⁺ × M(𝔸)¹` (`positiveFactor`,
  `normOneFactor`, `positivePointMap_mul_normOneFactor`). Its hypotheses come from
  `centralSplitTorusCharacter` and `characterRestrictionFiniteIndexStatement`.
- By `standardLeviCentralDirections`, there is `f : A_J → fam.T` with `fam.i ∘ f = ι ∘ a_J`.
  The real cocharacters of `A_J` map onto the annihilator of `J`. The positive torus point
  `s_T = f(z)` has `ι(s_T) = ι(z)`. It has norm one in `G`, because `a_G(a)` and `ι(n)` do. So
  it lifts to `s ∈ T₀⁺` (`exists_siegelTorus_lift_of_characterLog_eq_zero`), and
  `u = (a_J ≫ l)(z)` lies in the positive split component with `p(u) = a_G(s)`.
- The positive torus point `n_T = s_T⁻¹ t` maps to `n` in `M(𝔸)`, so it has norm one in `M`. The
  lift above for the Levi setup gives `b ∈ T₁⁺` with `k(b) = n_T`, hence `b_M(b) = n`, and (2)
  follows from `m' = z n`.
- For (3), write the logarithm of the positive point `z ∈ A_J⁺` as the functional of a real
  cocharacter `w` (`exists_cocharacterFunctional_eq`). The logarithm of `f(z)` is then the
  functional of `f_* w` (`characterLog_map`, `cocharacterFunctional_cocharacterMapReal`). Since
  `f_* w` lies in the annihilator of `J`, `log|α(s_T)| = 0` for `α ∈ J`. Hence
  `log|α(b)| = log|α(n_T)| = log|α(t)| = log|α(a)|`.
- For (4), `δ` is a finite product of powers of positive-root norms, hence multiplicative:
  `δ(a) = δ(s) δ(s⁻¹ a)`. Here `j(s⁻¹ a) = n_T = k(b)` and `b_M(b)` has norm one in `M`, so
  `δ(s⁻¹ a) = δ_M(b)` by `siegelModulus_eq_levi_of_normOne` (module
  `Langlands.Global.AdelicLeviSiegelModulus`).

## Chamber growth

`hasSiegelChamberGrowth_of_leviSiegelBound`: let `f : G(𝔸) → ℂ` satisfy
`f(p(u) g) = δ_P^{1/2}(u) f(g)` for `u` in the positive split component of `P_J`. Assume that for
every threshold `t` and compact `Ω ⊆ G(𝔸)` there is `C` with
`‖f(ι(b_M(b)) w)‖ ≤ C δ_M(b)^{1/2}` for `b` in the weak simple-root chamber of `M` of threshold
`t` (`weakSimpleRootChamber` for the Levi setup) and `w ∈ Ω`. Then
`fam.HasSiegelChamberGrowth j rho f` holds, with exponent `0` and constant `max C 0`.
`LeviSiegelBoundChamberGrowthStatement` quantifies this over all data, and
`leviSiegelBoundChamberGrowth` proves it.

*Proof.* Let `a` lie in the weak chamber of `G` of threshold `t`, let `w ∈ Ω`, and take
`(s, u, b)` from the decomposition. The simple roots of `M` are `J`, and the logarithms of `b`
at them are those of `a`, so `b` lies in the weak chamber of `M` of threshold `t`. By the
equivariance, `f(a_G(a) w) = δ_P^{1/2}(u) f(ι(b_M(b)) w)`. Since `p(u) = a_G(s)`,
`|δ_P^{1/2}(u)| = δ(s)^{1/2}` (`halfModulus_eq_siegelSqrt_of_positiveSplitComponent`, with
`standardNestedHalfModulusCompatibility`). Hence

`‖f(a_G(a) w)‖ ≤ δ(s)^{1/2} · C δ_M(b)^{1/2} = C δ(a)^{1/2}`.

## Relation to the sources

This is the comparison of an estimate on Siegel sets of a Levi `M` with the corresponding
estimate on the Siegel chambers of `G`, through the decomposition `𝔞₀ = 𝔞_M ⊕ 𝔞₀^M` of the
positive torus coordinates. The Library's `StandardParabolicFamily.exists_leviChamberLogDecay`
(module `Langlands.Global.AdelicLeviSiegelDecay`) makes the comparison in the other direction,
from `G` to `M`, as in the Levi reduction of Delorme, *On the spectral theorem of Langlands*,
Adv. Math. 426 (2023) 109107, proof of Lemma 3.10 (i). This module goes from `M` to `G`, which is
used when a growth estimate for `G` is derived from square integrability on the Levi.
