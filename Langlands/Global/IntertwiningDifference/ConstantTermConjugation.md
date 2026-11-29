# Constant terms along rationally conjugate subgroups

Here `G` and `H` are group schemes over a number field `F` and `f` is a complex function on `G(𝔸)`
that is left invariant under the rational subgroup of `G(𝔸)`: `f(z x) = f(x)` for `z ∈ G(F)`.

- `apply_out_mk_mul`: for a subgroup functor `A` of `G`, an adelic point `x` of `A` and
  `y ∈ G(𝔸)`, the value `f(x̃ y)` at the chosen representative `x̃` of the class of `x` in
  `A(F) \ A(𝔸)` equals `f(x y)`.
- `subgroupConstantTerm_comp_innerIso`: let `G` be affine and locally of finite type, `H` affine,
  `j : H → G` a closed immersion and `s` a rational point of `G`, and suppose that `j ≫ Int(s)`
  (the conjugate `s H s⁻¹`) is a closed immersion whose rational quotient
  `(s H s⁻¹)(F) \ (s H s⁻¹)(𝔸)` is compact. Then for every `g`,
  `subgroupConstantTerm F (j ≫ Int(s)) f (s g) = subgroupConstantTerm F j f g`.

## Proof

For the first statement, `x` and `x̃` have the same class, so `x x̃⁻¹` is a rational point of `A`,
hence its image in `G(𝔸)` lies in `G(F)`; writing `x̃ = (x x̃⁻¹)⁻¹ x` and using the invariance of
`f` gives the claim.

For the second, write `V₁` for the image of `j ≫ Int(s)`. The image of `j` is the preimage of
`V₁` under `Int(s)` (`SubgroupFunctor.range_eq_comap_of_iso_square`), so the constant term along
`j` at `g` is the integral over the rational quotient of that preimage. The homeomorphism
`AdelicSubgroupPoints.rationalQuotientIso` between the rational quotient of the preimage and that
of `V₁`, induced by conjugation by `s`, preserves the normalized measures; this is the Library
theorem `AdelicSubgroupPoints.integral_comp_rationalQuotientIso`, which assumes that the quotient
of `V₁` is compact and transports compactness to the quotient of the preimage
(`AdelicSubgroupPoints.rationalQuotientCompactSpace_comap`). After this change of variables it
remains to compare the integrands on the class of an adelic point `u` of the preimage. By
`apply_out_mk_mul` on both sides the chosen representatives may be replaced by `s u s⁻¹`
(`affinePointsTarget_innerIso_hom`) and by `u`, and
`f(s u s⁻¹ s g) = f(s u g) = f(u g)` by the invariance of `f` under the rational point `s`.
