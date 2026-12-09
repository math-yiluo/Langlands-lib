# The shift of the standard lattice chain and the index of a lattice in `D^m`

Let `K` be a nonarchimedean local field, `D` a finite-dimensional central division algebra over
`K` with uniformizer `ϖ` (`uniformizer K D`) and lattices `𝔭^j = lattice K D j`, and let
`Λ_s = stdLattice K D m s` (`s : ℤ`) be the standard lattices in `D^m = Fin m → D` of
`Langlands.Algebra.DivisionColumnLattices`: `v ∈ Λ_s` when `v a ∈ 𝔭^{e_s(a)}` for every
coordinate `a`, with `e_s(a) = stdExp m s a = ⌊(s + a)/m⌋`. Matrices act on the left;
`latMap m X L` is the image `X L`, and `rmulLat m L x` is the right translate `L x`.

This module constructs the element `Π` of `GL_m(D)` that moves the standard chain one step,
`Π Λ_s = Λ_{s+1}`, and attaches to each lattice `L = g Λ_0` its index `deg g`, where `deg` is the
degree `matDeg` of `Langlands.Algebra.DivisionColumnDegree` (for `m > 0`, `deg g` is the
`K`-valuation of the determinant of `g` acting on the `K`-vector space `D^m`, divided by the
reduced degree `d` of `D`). The element `Π` is the one-step shift of the standard periodic
lattice chain `(Λ_s)_{s ∈ ℤ}`. For `m > 0`, in the lattice-chain description of the parahoric
subgroups of `GL_m(D)` (Bruhat–Tits), the normalizer of the Iwahori subgroup (the stabilizer of
the chain) maps onto `ℤ` by the shift it induces on the chain, with kernel the Iwahori subgroup
itself; the class of `Π` generates this quotient `ℤ`. Compare C. J. Bushnell and A. Fröhlich,
*Non-abelian congruence Gauss sums and p-adic simple algebras*, Proc. London Math. Soc. (3) 50
(1985), (1.2.6)–(1.2.8)(i), printed p. 214, where the unit group of a hereditary order is the
kernel of the chain-shift homomorphism on its normalizer. The index counts the position of a
lattice in a chain, with `idx (L ϖ) = idx L + m`.

## Statements

All declarations are in the namespace `Langlands.CentralDivision`.

- `val_finRotate`: the cyclic rotation `finRotate m` sends `a` to `a + 1`, or to `0` when
  `a + 1 = m`.
- `stdExp_finRotate_of_ne`, `stdExp_finRotate_of_eq`: `e_s(a + 1) = e_{s+1}(a)` when
  `a + 1 ≠ m`, and `e_{s+1}(m - 1) = e_s(0) + 1`.
- `shiftDiag K D m`, `shiftDiagInv K D m`: the diagonal entries `(1, …, 1, ϖ)` and their
  inverses.
- `shift K D m`: the unit `Π = diag(1, …, 1, ϖ) · P` of `M_m(D)`, where `P` is the permutation
  matrix of `finRotate m`. `shift_mulVec_apply`: `(Π v) a = shiftDiag a · v (a + 1)`, so
  `(Π v) a = v (a + 1)` for `a < m - 1` and `(Π v) (m - 1) = ϖ v 0`.
- `shift_mulVec_mem_iff`: `Π v ∈ Λ_{s+1}` if and only if `v ∈ Λ_s`.
- `latMap_shift_stdLattice`: `Π Λ_s = Λ_{s+1}`; `latMap_shift_zpow_stdLattice`:
  `Π^k Λ_s = Λ_{s+k}` for all integers `k`.
- `mem_parahoricUnits_image_add`: for a finite set `t` of integers,
  `g ∈ P_{t + k}` if and only if `Π^{-k} g Π^k ∈ P_t`, where `P_t = parahoricUnits K D m t` is the
  parahoric subgroup of `Langlands.Algebra.DivisionParahoric` and `t + k` is the image of `t`
  under `s ↦ s + k`.
- `matDeg_shift`: `deg Π = 1` for `m > 0`.
- `latIdx K D m L`: the index of `L`, defined as `deg g` for a chosen unit `g` with
  `g Λ_0 = L`, and as `0` when there is no such `g`.
- `latIdx_latMap`: `idx (g Λ_s) = deg g + s` for `m > 0`; in particular the index does not
  depend on the chosen `g`.
- `latIdx_rmulLat`: `idx (L ϖ) = idx L + m` for every lattice `L` (`IsLattice`) and `m > 0`.
- `exists_latIdx_of_between`: for `m > 0`, if `L` is a lattice and `L'` is a right integral subgroup
  (`IsRightIntegral`) with `L ϖ ⊆ L' ⊆ L`, then `idx L' = idx L + s` for some natural number
  `s ≤ m`, with `L' = L` when `s = 0` and `L' = L ϖ` when `s = m`.

## Proofs

`val_finRotate` is `coe_finRotate` with the case `a = last` rewritten as `a + 1 = m`. For the
exponents, `e_s(a + 1) = ⌊(s + a + 1)/m⌋ = e_{s+1}(a)` directly, and
`e_{s+1}(m - 1) = ⌊(s + m)/m⌋ = ⌊s/m⌋ + 1 = e_s(0) + 1`.

`Π` is a unit with inverse `P⁻¹ · diag(1, …, 1, ϖ⁻¹)`, by `permMatrix_mul` and multiplication of
diagonal matrices. Its action on vectors is the product of the permutation action
(`PEquiv.toMatrix_toPEquiv_mulVec`) and the diagonal action. For `shift_mulVec_mem_iff`, the
condition `(Π v) a ∈ 𝔭^{e_{s+1}(a)}` is, coordinate by coordinate, the condition
`v (a + 1) ∈ 𝔭^{e_s(a + 1)}`: for `a + 1 ≠ m` by the first exponent identity, and for
`a = m - 1` because `ϖ x ∈ 𝔭^{j+1}` exactly when `x ∈ 𝔭^j`
(`uniformizer_zpow_mul_mem_lattice_iff`) together with the second identity. Since `finRotate m`
is a bijection, these conditions over all `a` are the conditions `v b ∈ 𝔭^{e_s(b)}` over all `b`.
This gives `Π Λ_s ⊆ Λ_{s+1}`, and every `u ∈ Λ_{s+1}` is `Π (Π⁻¹ u)` with `Π⁻¹ u ∈ Λ_s`.

The statement for `Π^k` follows by induction on `k` in both directions, using
`latMap_mul` and, for negative powers, `Π⁻¹ Λ_s = Π⁻¹ (Π Λ_{s-1}) = Λ_{s-1}`. For
`mem_parahoricUnits_image_add`, `g Λ_{s+k} = Λ_{s+k}` is equivalent to
`Π^{-k} g Π^k Λ_s = Λ_s` after writing `Λ_{s+k} = Π^k Λ_s` and applying `Π^{-k}` or `Π^k`.

`matDeg_shift` applies `matDeg_eq_of_latMap_eq` (`g Λ_0 = h Λ_s` implies
`deg g = deg h + s`) to `Π Λ_0 = Λ_1 = 1 · Λ_1`.

For `latIdx_latMap`, `g Λ_s = (g δ_s) Λ_0` for the standard diagonal element `δ_s`
(`latMap_stdDiag`), so the defining condition of `latIdx` holds; for the chosen `g'` with
`g' Λ_0 = g Λ_s`, `matDeg_eq_of_latMap_eq` gives `deg g' = deg g + s`. For `latIdx_rmulLat`,
every lattice is `g Λ_0` (`exists_eq_latMap_stdLattice_zero`), and
`(g Λ_0) ϖ = g (Λ_0 ϖ) = g Λ_m` (`rmulLat_stdLattice`). For `exists_latIdx_of_between`, the
adapted basis theorem for the chain `{L'}` inside `L ⊇ L' ⊇ L ϖ`
(`exists_latMap_stdLattice_of_isChain`) gives `g` with `g Λ_0 = L` and `L' = g Λ_s` for some
`0 ≤ s ≤ m`; then `idx L' = deg g + s = idx L + s`, `s = 0` gives `L' = g Λ_0 = L`, and
`s = m` gives `L' = g Λ_m = L ϖ`.
