# The grades of the roots-of-unity action through `α` are eigenspaces of `Lie(α)`: proof

Module `Langlands.Endoscopy.Weighted.FacetRootsGradeProof`.

It proves `Langlands.Endoscopy.Weighted.Facet.RootsGradeStatement` (stated in
[`FacetGeometricPieces`](FacetGeometricPieces.md)) as the theorem
`Langlands.Endoscopy.Weighted.Facet.rootsGrade`.

The setting: `K` is a field, `G` an affine group scheme over `K`, `m ≥ 1`,
`ζ ∈ K` a primitive `m`-th root of unity and `α` an automorphism of `G` with
`α ^ m = 1`. The diagonalizable group `D(ℤ/m) = FiniteOrderAction.rootsGroup K m`
(the group `μ_m` of `m`-th roots of unity) acts on `G` through
`FiniteOrderAction.rootsAction K m hζ α hα`: on a test scheme on which the label
of a point `h` (the locally constant exponent `i` with `χ_h(1) = ζ ^ i`,
`FiniteOrderAction.pointLabel`) is constantly `i`, the point `h` acts by `α ^ i`.
The grade `r ∈ ℤ/m` of this action, `GradedNilpotent.grade`, is the weight space
in `Lie(G)(K)` of the character of `D(ℤ/m)` of label `r`. The theorem says: for
`n ∈ ℤ` and `X ∈ Lie(G)(K)`,

  `X` lies in the grade `n mod m` if and only if `Lie(α) X = ζ ^ n • X`,

where `Lie(α)` is `Lie.targetMapLinear α.asIso.hom K`.

The proof uses neither a finiteness hypothesis on `G` nor a decomposition of
`Lie(G)` into grades. It works from the definition of the weight space
(`AutomorphicAction.mem_lieWeightSpace`): `X` lies in the grade `r` if and only
if, for every `K`-algebra `A` and every `A`-point `t` of `D(ℤ/m)`, the
differential of the action of `t` sends the image `X_A` of `X` in `Lie(G)(A)` to
`χ_r(t) • X_A`, where `χ_r` is the character of label `r`. Elements `r` of `ℤ/m`
enter exponents through their representatives `r.val ∈ {0, …, m - 1}`.

## Auxiliary facts on points of `D(ℤ/m)`

These lemmas lie in the namespace `Langlands.GroupScheme.FiniteOrderAction`.
Here `pointUnit h` is the value of the character of the point `h` at the
generator `1`, and `zetaSection ζ T` is the image of `ζ` in the global sections
of the test scheme `T`.

- `pointUnit_eq_of_label`: if the label of a point `h` of `D(ℤ/m)` on `T` is
  constantly `i`, then `pointUnit h = ζ ^ i` (as `zetaSection ζ T ^ i.val`).
  Both sides are `m`-th roots of unity in `Γ(T)` (`pointUnit_pow`, and
  `(ζ ^ i) ^ m = 1` by `GradedNilpotent.zetaSection_pow_eq_one`). The integer
  `m` is invertible in `K`, hence nonzero in every residue field of `T`, and by
  the definition of the label (`pointLabel_eq_iff`) both sides have the same
  image in every residue field. `GradedNilpotent.eq_of_pow_eq_one_of_Γevaluation_eq`
  then gives the equality.
- `pointUnit_zetaPoint`: the point `zetaPoint hζ T`, whose character is
  `i ↦ ζ ^ i`, has generator value `ζ`.
- `zetaSection_algSpec`: on `Spec A`, the section `ζ` is the image of
  `algebraMap K A ζ` under the inverse of `Scheme.ΓSpecIso`.
- `algSpec_map_appTop_inv`: pulling a global function `a` of `Spec A` back along
  the spectrum of a `K`-algebra map `f : A → B` gives the function `f a` of
  `Spec B`. This and the previous fact are instances of
  `HopfPrimitive.appTop_specMap_inv`.
- `characterValue_evalCharacter`: the value at an `A`-point `t` of the character
  of label `r` (`DiagonalizableCharacter.evalCharacter` at `r`, read in `A` by
  `Lie.characterValue`) is `pointUnit t ^ r.val`, transported to `A` by
  `Scheme.ΓSpecIso`. It writes `r` as `r.val` times the generator
  (`GradedNilpotent.ofAdd_one_pow_val`) and uses that the character is
  multiplicative.
- `comp_epsilonScale_eq`: let `f : U → Spec A[ε]` and `c, c' ∈ A`. If the
  functions `c` and `c'` (in `A[ε]`) have the same pullback along `f`, then `f`
  followed by the spectrum of the epsilon scaling by `c`
  (`GeneralLinear.DualNumber.epsilonScaleAlg`, `a + bε ↦ a + cbε`) equals `f`
  followed by the spectrum of the epsilon scaling by `c'`. Both composites map
  into an affine scheme, so by `ext_of_isAffine` it suffices to compare them on
  global sections. There the scaling sends `a + bε` to `a + c · bε`, and its
  pullback along `f` depends on `c` only through the pullback of `c`.

## Grade implies eigenvector: `targetMapLinear_eq_of_mem_grade`

Let `X` lie in the grade `r`. Apply the weight-space condition with `A = K` and
`t = zetaPoint hζ` on `Spec K`. The image of `X` in `Lie(G)(K)` is `X` itself
(`lieKernelMap_id`). The character of label `r` takes the value `ζ ^ r.val` at `t`
(`characterValue_evalCharacter`, `pointUnit_zetaPoint`, `zetaSection_algSpec`).
The label of `t` on the dual-number spectrum is constantly `1`
(`pointLabel_comp`, `pointLabel_zetaPoint`). So by `comp_actPoints_of_label`
the point `t` acts there by `α ^ 1 = α` (`powHom_mod`, `powHom_one`), and the
differential of the action of `t` is `Lie(α)`. Hence `Lie(α) X = ζ ^ r.val • X`.

## Eigenvector implies grade: `mem_grade_of_targetMapLinear_eq`

Suppose `Lie(α) X = ζ ^ r.val • X`. Fix a `K`-algebra `A` and an `A`-point `t`.
Let `Z = X_A` and let `d` be the image of `ζ` in `A`.

1. `Lie(α) Z = d ^ r.val • Z`, since `Lie(α)` commutes with base change
   (`lieKernelTargetLinear_map`).
2. By induction on `k`, the dual-number point `Z` followed by `α ^ k`
   (`powHom α k`) is the vector `(d ^ r.val) ^ k • Z`. The induction step uses
   `powHom_add`.
3. The differential of the action of `t` sends `Z` to the point `Z` followed by
   the action of the constant point of `t` on `Spec A[ε]`. To compare it with
   `χ_r(t) • Z`, `ConstantFinite.hom_ext_of_const`, applied to the label of the
   constant point, reduces the claim to every morphism `f : U → Spec A[ε]` along
   which this label is constantly some `i`.
4. Along such an `f` the action is `α ^ i` (`comp_actPoints_of_label`). By step 2
   the left side becomes the vector `(d ^ r.val) ^ i.val • Z`. Both sides are now
   the point `Z` followed by an epsilon scaling (`lieKernel_smul_toMul`,
   `lieKernelScale_val`): by `(d ^ r.val) ^ i.val` on the left and by `χ_r(t)`
   on the right.
5. By `comp_epsilonScale_eq` it remains to show that the two scalars have the
   same pullback along `f`. Write `incl : Spec A[ε] → Spec A` for the morphism
   induced by the inclusion `A → A[ε]`. The label of `(f ≫ incl) ≫ t` is
   constantly `i`. So the pullback of `χ_r(t)` is
   `(f ≫ incl)^*(pointUnit t) ^ r.val = (ζ ^ i.val) ^ r.val`, by
   `characterValue_evalCharacter`, `pointUnit_comp` and `pointUnit_eq_of_label`.
   The pullback of `(d ^ r.val) ^ i.val` is `ζ ^ (r.val * i.val)`, by
   `zetaSection_algSpec`, `GradedNilpotent.zetaSection_pow` and
   `zetaSection_comp`. These two sections agree.

## The theorem `rootsGrade`

For `n ∈ ℤ`, `ζ ^ n = ζ ^ (n mod m).val`. By `ZMod.val_intCast` the exponent on
the right is `n % m`, and `n = n % m + m · (n / m)` (`Int.emod_add_mul_ediv`)
with `ζ ^ m = 1`. The two directions above, with `r = (n : ZMod m)`, give the
equivalence.
