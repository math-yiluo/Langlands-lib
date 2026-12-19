# Integrality of the Levi component of an integral point of a dynamic parabolic

Let `R` be a domain, `K` its specified fraction field, and
`M : IntegralModel R K G` a supplied model of the group scheme `G` over
`Spec K`, with `G` separated over `Spec K`. All rings and schemes use one
universe `u`. Let `χ : 𝔾_{m,R} ⟶ M.group` be a cocharacter of the model and

`χK = Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom`

its generic fibre, a cocharacter of `G`. Write `P(χK)`, `U(χK)` and `Z(χK)`
for the dynamic parabolic, dynamic unipotent subgroup and dynamic centralizer
of `χK` (`Dynamic.parabolic`, `Dynamic.unipotent`, `Dynamic.centralizer`), in
the sense of Conrad–Gabber–Prasad, *Pseudo-reductive groups*, §2.1.

## Statement

`IntegralModel.mem_integralPoints_of_unipotent_mul` states: if `w` is a
`K`-point of `U(χK)`, `y` a `K`-point of `Z(χK)`, and the product `w * y` is
an integral point of `M` (lies in `M.integralPoints`), then `y` is an
integral point of `M`.

In other words, for an integral point of `P(χK)` the Levi component in the
decomposition `P(χK) = U(χK) ⋊ Z(χK)` is again integral. Mathematically,
`y` is the limit as `t → 0` of `χK(t) (w y) χK(t)⁻¹`, and the limit of an
integral orbit map is integral; the Lean proof makes this precise as follows.

## Proof

1. The orbit of `w` under `χK` has limit `1` (`Dynamic.mem_unipotent`), and the
   orbit of `y` is constant with limit `y`
   (`Dynamic.hasLimit_of_mem_centralizer`); by `Dynamic.HasLimit.mul` the
   orbit of `w * y` has limit `y`. In particular `w * y` lies in `P(χK)`.
2. The model group `M.group` is affine over `Spec R`, so the chosen affine
   representative `Dynamic.Affine.parabolicHom χ` of the integral dynamic
   parabolic is a closed subgroup (`Dynamic.Affine.isClosedSubgroup_parabolicHom`)
   whose generic fibre represents `P(χK)`
   (`IntegralModel.isRepresentedBy_generic_parabolic`). Hence `w * y` lies in
   the intersection of `M.integralPoints` with the image of the generic
   parabolic, which `IntegralModel.integralPoints_inf_range_genericHom`
   identifies with the image of the integral sections `p` of the parabolic
   scheme. So `w * y = M.subgroupPointMap (parabolicHom χ) p`.
3. The integral section `x` of `M.group` given by `p` lies in the integral
   dynamic parabolic `P(χ)`, so its orbit extends over `𝔸¹_R` by some `e`, with
   limit `evalZero e`, an integral section.
4. Restricting `e` to the generic point (`IsOrbitExtension.whiskerRight`,
   `Dynamic.evalZero_whiskerRight`), transporting along the base change
   (`Dynamic.hasLimit_baseChange_iff`, `baseChangePointsEquiv_baseChangeSectionHom`)
   and composing with `M.genericIso.hom` (`Dynamic.HasLimit.comp_hom`) shows
   that the orbit of `w * y` under `χK` has limit
   `M.integralPointMap (evalZero e)`.
5. Limits are unique because `G` is separated (`Dynamic.HasLimit.unique`), so
   `y = M.integralPointMap (evalZero e)` is integral.
