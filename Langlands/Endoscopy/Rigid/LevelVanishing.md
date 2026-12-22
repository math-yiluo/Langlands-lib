# Finite-level cocycles of `u` that die in a lower level

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016), 559–632 (source id `kaletha-rigid-inner-forms-2016`), proof of Theorem 3.1
(printed p. 571). This file combines the two steps of
`Langlands.Endoscopy.Rigid.LevelCoboundary` into the statement that every finite level of `u`
has a level above it whose `H¹` dies under the transition map, given the norm condition at
one intermediate level as a hypothesis.

## Characteristic zero and roots

- `charZero_of_isLocalInvariant`: if `inv` is a local invariant in the sense of
  `IsLocalInvariant` (`Langlands.Endoscopy.Rigid.Gerbe`), then `F` has characteristic zero:
  this is a hypothesis of the nonarchimedean case, and in the archimedean case `F` is
  isomorphic to `ℝ` or `ℂ`.
- `exists_pow_eq_of_isSepClosed`: in a separably closed field of characteristic zero every
  unit has an `n`-th root (`IsSepClosed.exists_pow_nat_eq`; `n` is invertible).

## The norm condition for invariant maps

`exists_prod_fibre_levelInv_eq_pow` derives the hypothesis of the Shapiro step
`exists_transitionMaps_eq_coboundary` from the following formulation in terms of
`Γ`-invariant maps: for levels `l ≤ j` of the same order `n`, the transition image of every
`Γ`-invariant map in `Maps(Γ/N_j, Kˣ)` is the `n`-th power of a `Γ`-invariant map in
`Maps(Γ/N_l, Kˣ)`. Under `Maps(Γ/N, Kˣ)^Γ = (K^N)^×` this says that the norm from `E_j` to `E_l`
takes values in `E_l^{×n}`. The proof applies it to the invariant map `levelInv j e` and
evaluates at the trivial coset, where the transition map is the product over the fibre (the
exponent `n_j / n_l` is `1`); the value at the trivial coset of an invariant map is fixed by
`N_l` (`apply_one_fixed_of_smul_eq`).

## Killing finite-level cocycles

`exists_le_transitionU_eq_coboundary`: assume every unit of `K` has an `n`-th root for every
`n ≥ 1`, and let `i` be a level for which some `j ≥ i` of the same order satisfies the norm
condition above. Then there is a level `k ≥ i` such that for every locally constant
`1`-cocycle `z : Γ → u_k(K)` there is `x ∈ u_i(K)` with `p(z(σ)) = x⁻¹ · σ(x)` for all `σ`,
where `p : u_k → u_i` is the transition map.

Proof: take `k = (N_j, n [Γ : N_j])`. By `exists_levelR_cocycle_lift`, the image of `z` in
`u_j` is the class of a locally constant cocycle `y` with values in `R_{E_j/F}[n]`; by
`exists_transitionMaps_eq_coboundary` its image in `R_{E_i/F}[n]` is `σ ↦ σ(g) · g⁻¹`. As
`u_k → u_j → u_i` is the transition map `u_k → u_i` (`transitionU_comp`), `x` is the class of
`g`.
