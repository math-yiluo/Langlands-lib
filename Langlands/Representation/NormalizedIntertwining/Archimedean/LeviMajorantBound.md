# Bounds for the block Levi majorant of a principal series vector

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviMajorantBound`.

Let `F` be `ℝ` or `ℂ` (`RCLike F`), `d = [F : ℝ]`, `K = U(N)` (`unitaryCompact F N`) and let `B`
be a block shape of `N` with unipotent radical `U_B` (`B.unipotentSubgroup F`), block Levi
embedding `emb = B.leviEmbedding F` and compact block Levi `K_M = compactLevi F B` (module
`LeviCurve`). For a word `D` of matrices, the module `RightDerivativeCalculus` defines the majorant

`G_D(h) = leviSupMajorant F B D f h = sup_{y ∈ K_M} |R(D)(R(h) f)(y)|`,

where `R(D)` is the iterated right derivative and `R(h)` is right translation. This module bounds
`G_D` when `f` is a `K`-finite vector of a principal series on the singleton shape and `D`
consists of directions of `K_M` (`compactLeviDirections B`: block-diagonal embeddings of
skew-Hermitian matrices of one block).

The principal series uses the refined parameter `s̃ = singletonParameter B s`, that is,
`s̃_l = s_{block(l)}` with `block(l) = B.coordinateBlock l` (module `TransferCombinatorics`). The
bound has the shape `∏_i ‖det m_i‖_F^{λ_i + ρ^B_i} ‖m‖_H^{c₀}` on `m u κ`, the shape of majorant
whose intertwining integrals converge for `λ` in a cone. Its exponent of the height does not
depend on `s` or `f`. The bound is an estimate assembled from the results of
`RightDerivativeCalculus`, `LeviCurve` and `LeviWeightBound`.

Norms on `M_N(F)` are the `ℓ^∞` operator norms. The height is the Library's
`unitHeight g = max 1 (max ‖g‖ ‖g⁻¹‖)`. The normalized absolute value
`normalizedDeterminantAbs F n m = |det m|^d` is written `‖det m‖_F`, and `ρ^B_i`, `ρ_l` are
the Library's `blockHalfExponent B.size i` and `blockHalfExponent (singletons N).size l`.

## Main statements

- `rightTranslation_unipotent_mul_eqOn`: if `f` is invariant on the left under the upper
  unitriangular group, `u ∈ U_B` and `h ∈ GL_N(F)`, then `R(u h) f` and `R(h) f` agree on `K_M`.
- `leviSupMajorant_unipotent_mul`: for `f ∈ inducedSpace π s` with `π` on the singleton shape,
  `D` in the directions of `K_M` and `u ∈ U_B`, `G_D(u h) = G_D(h)`.
- `rightDerivative_mem_inducedKFinite`: `R(X)` maps `inducedKFinite π s` to itself, for any block
  shape.
- `exists_leviSupMajorant_le`: let `π` be a family of one-dimensional blocks on the singleton
  shape whose `K`-finite vectors are the multiples of functions `χ_l` with `χ_l(1) = 1` and
  `‖χ_l(singletonLevi F a l)‖ ≤ C_χ |a_l|^{α_l}`. Then there is `c₂` such that for every word
  `D` of directions of `K_M`, every `s : Fin B.length → ℂ` and every
  `f ∈ inducedKFinite π (singletonParameter B s)` there is `C ≥ 0` with

  `G_D(emb(m) u κ) ≤ C ∏_i ‖det m_i‖_F^{Re s_i + ρ^B_i} · unitHeight(emb(m))^{2|D| + c₂}`

  for all `m` in the block Levi, `u ∈ U_B` and `κ ∈ K`. The proof takes
  `c₂ = d ∑_l (|ρ_l − ρ^B_{block(l)}| + |α_l|)`.

## Proofs

`rightTranslation_unipotent_mul_eqOn`: for `y = emb(k) ∈ K_M`, the element `y u y⁻¹` lies in
`U_B`, because a block Levi element normalizes `U_B`
(`PrincipalSeries.leviEmbedding_conj_mem_unipotentSubgroup`), and `U_B` is upper unitriangular
(`BlockShape.unipotentSubgroup_le_upperUnipotent`). Hence `f(y u h) = f((y u y⁻¹) y h) = f(y h)`.

`leviSupMajorant_unipotent_mul`: a vector of `inducedSpace π s` on the singleton shape is
invariant on the left under the singleton unipotent radical, which is the upper unitriangular
group (`singletons_unipotentSubgroup`). Right translates of smooth functions are smooth
(`rightTranslation_mem_inducedSpace`). Since `R(u h) f = R(h) f` on `K_M` and the letters of `D`
are directions of `K_M`, the locality lemma `iteratedRightDerivative_eqOn_compactLevi` gives
`R(D)(R(u h) f) = R(D)(R(h) f)` on `K_M`. The two suprema are then over the same set of values.

`rightDerivative_mem_inducedKFinite` combines the Library's `rightDerivative_mem_inducedSpace` and
`rightDerivative_mem_kFiniteVectors`.

`exists_leviSupMajorant_le`:

1. Write `emb(m) u κ = (emb(m) u emb(m)⁻¹) · emb(m) κ`, where the first factor lies in `U_B`, and
   use `leviSupMajorant_unipotent_mul` to reduce to `h = emb(m) κ`.
2. For `y ∈ K_M`, the Library lemma `iteratedRightDerivative_rightTranslation` gives
   `R(D)(R(h) f)(y) = R(h⁻¹ D h) f (y h)`.
3. The space `S = inducedKFinite π s̃` consists of smooth functions, is stable under right
   derivatives, and each of its members is bounded by a multiple of the Borel weight
   `W = borelWeight (Re s̃_l + ρ_l) |α_l|` (`exists_norm_le_borelWeight`).
   `exists_bound_iteratedRightDerivative_adjointInv` therefore yields `C₀ ≥ 0` with
   `|R(h⁻¹ D h) f (z)| ≤ C₀ (‖h‖ ‖h⁻¹‖)^{|D|} W(z)`.
4. With `C_K ≥ 1` bounding `U(N)` and `H = unitHeight(emb(m))`, we have `‖h‖ ≤ H C_K` and
   `‖h⁻¹‖ ≤ C_K H`, so `(‖h‖ ‖h⁻¹‖)^{|D|} ≤ (C_K² H²)^{|D|}`.
5. Since `Re s̃_l + ρ_l = (Re s_{block(l)} + ρ^B_{block(l)}) + (ρ_l − ρ^B_{block(l)})`,
   `exists_borelWeight_le` bounds `W(y emb(m) κ)` by
   `∏_i ‖det m_i‖_F^{Re s_i + ρ^B_i} (C_W H)^{c₂}`, with
   `c₂ = d ∑_l (|ρ_l − ρ^B_{block(l)}| + |α_l|)`.
6. Multiplying, the bound holds with `C = C₀ C_K^{2|D|} C_W^{c₂}` and exponent `2|D| + c₂`.
