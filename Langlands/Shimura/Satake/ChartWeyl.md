# Weyl group elements as points of the level

Module `Langlands.Shimura.Satake.ChartWeyl`, namespace
`Langlands.Shimura.KottwitzUnramified.Satake`.

## Setting

`localWeylGroup E K p n` is the Library's relative Weyl group of the chart torus. It consists
of families `s = (s_w)` of permutations of the positions at the places `w ∣ p` with
`s_{w̄}(rev k) = rev(s_w k)`. It acts on the cocharacter lattice `localCocharacters E K p n` by
`weylAct`: `(s • λ)_w(k) = λ_w(s_w⁻¹ k)`, with the multiplier exponent unchanged.

## Declarations

- `weylDistribMulAction`: `weylAct` as a `DistribMulAction` of the Weyl group on the lattice,
  with `weyl_smul_def`, `weyl_smul_apply` and `weyl_smul_snd`. The Weyl group is finite.
- `permMatrixProduct K p n s`: the permutation matrices `e_j ↦ e_{s_w j}`, that is, entry `1` at
  `(s_w j, j)` and `0` elsewhere, at every place (`permMatrixProduct_apply`). They are
  multiplicative (`permMatrixProduct_mul`, `permMatrixProduct_one`) and integral
  (`permMatrixProduct_integral`). `permUnit` is the same as a unit. Conjugating a diagonal matrix
  product by them permutes the diagonal entries (`permMatrixProduct_mul_diagonal`).
- `transportedInvolution_permMatrixProduct`: for `s` in the Weyl group, the transported
  involution `θ` sends the permutation matrices of `s` to those of `s⁻¹`. Since
  `θ(x)_w k l = c_w(x_{w̄}(rev l)(rev k))` and `s_{w̄}(rev k) = rev(s_w k)`, the entry is `1`
  exactly when `l = s_w k`. Hence `P θ(P) = 1` (`permUnit_similitude`).
- `weylPoint c : localWeylGroup E K p n →* LocalPoints σ p` sends `s` to the point with matrix
  coordinates `permMatrixProduct K p n s` (`pointUnit_weylPoint`) and multiplier `1`
  (`weylPoint_multiplier`). It is built with the Library's `mkPoint`. It takes values in the
  level (`weylPoint_mem_level`).
- `weylPoint_conj_cocharPoint`: `ṡ · λ(p) · ṡ⁻¹ = (s • λ)(p)` for `ṡ = weylPoint c s`.

## Source

For the maximal split subtorus `S` of the diagonal chart torus `T`, the relative Weyl
group is `N_G(S)(ℚ_p) / Z_G(S)(ℚ_p)`, where `Z_G(S) = T`. Cartier,
*Representations of p-adic groups: a survey*, Corvallis I (1979), §§3.2 and 3.5 (printed
pp. 134 and 140), source `cartier-1979-representations-padic-groups`, uses this quotient
and chooses representatives in `K`. The chart realizes these representatives by
permutation matrices in the level.
