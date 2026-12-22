# The adjoint action of a dynamic unipotent subgroup to first order

The module `Langlands.Endoscopy.Weighted.AdjointUnipotentExpansion` states one proposition,
`AdjointUnipotentExpansionStatement`, and proves nothing.

## Statement

Let `k` be a field, `H` a smooth affine group over `k`, `G` an affine group locally of finite type
over `k`, `ι : H ⟶ G` a homomorphism and `χ : 𝔾_m ⟶ H` a cocharacter. Write `𝔤(w)` for the
weight space `weightSpace (χ ≫ ι) (Gm.powerHom _ w)` of `Lie(G)(k)`, and `𝔤(≥ n)` for
`weightAtLeast (χ ≫ ι) n`, the sum of the `𝔤(w)` with `w ≥ n`. A rational point `g` of `G` acts
on `Lie(G)(k)` by the adjoint action `g • Y` (`RationalLie.rationalAdjoint`), and
`dι = Lie.targetMapLinear ι k`. The statement has two parts.

1. For every rational point `u` of `U_H(χ) = Dynamic.unipotent χ` and every `Y ∈ 𝔤(w)`,
   `Ad(ι u) Y - Y ∈ 𝔤(≥ w + 1)`.
2. For every `j ≥ 1` and every `z` of `χ`-weight `j` in `Lie(H)(k)`, there is a rational point `u`
   of `U_H(χ)` such that `Ad(ι u) Y - Y - ⁅dι z, Y⁆ ∈ 𝔤(≥ w + j + 1)` for every `w` and every
   `Y ∈ 𝔤(w)`.

## Origin

The sources are Conrad, Gabber and Prasad, *Pseudo-reductive groups*, 2nd edition (source
`conrad-gabber-prasad-2015-pseudo-reductive`, SHA-256
`1b77af44c90211db9a3efa50896a3722f4fd2df332b7ce2ec52202eb243e7f54`). The PDF page is the printed
page plus 26.

- Part 1. By definition of `U_H(χ)`, `χ(t) u χ(t)⁻¹ → 1` as `t → 0`. Hence `Ad(ι u)` preserves
  the filtration `𝔤(≥ n)` and induces the identity on each `𝔤(w)`: on the block from `𝔤(w)` to
  `𝔤(w')`, conjugation by `χ(t)` multiplies `Ad(ι u)` by `t^(w' - w)`, and the limit at `t = 0`
  must exist and be the identity. Compare CGP, Proposition 2.1.8 (printed p. 53).
- Part 2. Since `H` is smooth, `U_H(χ)` is a smooth connected `k`-split unipotent group
  (CGP, Proposition 2.1.8(3),(4) and Proposition 2.1.10, printed pp. 53 and 58). It has the
  decreasing filtration by the subgroups `U_j` attached to the semigroups of weights `≥ j`
  (CGP, Proposition 3.3.6, printed p. 109). The quotients `V_j = U_j / U_(j+1)` are vector
  groups of weight `j` with `Lie(V_j)` equal to the weight-`j` part of `Lie(H)`, and they carry a
  unique `𝔾_m`-equivariant linear structure (CGP, Lemma 3.3.8, printed p. 111). The group
  `U_(j+1)` is `k`-split, so its Galois cohomology vanishes and `U_j(k) → V_j(k)` is onto. The
  map `u ↦ Ad(ι u) - 1`, restricted to `𝔤(w)` and taken modulo `𝔤(≥ w + j + 1)`, is a
  homomorphism on `U_j` that vanishes on `U_(j+1)`. It therefore induces a `𝔾_m`-equivariant
  homomorphism of vector groups `V_j → Hom(𝔤(w), 𝔤(w + j))`, with weight `j` on both sides.
  Such a homomorphism is linear, since a Frobenius twist would change the weight, and so it
  equals its differential, which is `z ↦ ⁅dι z, ·⁆`. A point `u` of `U_j(k)` over `z` gives
  part 2. Part 2 is stated as an existence, so it does not depend on the sign convention of the
  bracket.

Part 2 needs `H` to be smooth. For `H = α_p ⋊ 𝔾_m` in characteristic `p`, with `χ` the
inclusion of `𝔾_m` acting with weight `j` on `α_p`, the Lie algebra of `U_H(χ)` is nonzero in
weight `j`, but `U_H(χ)` has only the trivial rational point.

## Use

Let `Y ∈ 𝔤(2)` be such that `z ↦ ⁅dι z, Y⁆` maps the `χ`-weight-`i` part of `Lie(H)(k)` onto
`𝔤(i + 2)` for every `i ≥ 1`. Then the statement gives, by successive approximation along the
weights, that every vector of `Y + 𝔤(≥ 3)` is `Ad(ι u) Y` for some rational point `u` of
`U_H(χ)`. This is the homogeneity step that makes a rational cocharacter adapted to a nilpotent
element, as in Jantzen, *Nilpotent orbits in representation theory*, §5.
