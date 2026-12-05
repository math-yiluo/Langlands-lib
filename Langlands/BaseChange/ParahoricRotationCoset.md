# Cosets of periodic parahoric subgroups and the support in Waldspurger VI 4

`Langlands.BaseChange.ParahoricRotationCoset` proves
`parahoricRotationCoset : ParahoricRotationCosetStatement`, together with the lemmas it collects.

## Setting

`F` is a non-archimedean local field with uniformizer `π` (`hπ : Irreducible π`) and `n = m + 1`.
From `Langlands.BaseChange.CompositionParahoric`: for a block shape `B` of `n`,
`compositionChain hπ B` is its composition lattice chain in `F^n`, `J0 F (blkOf B)` its parahoric
subgroup of `GL_n(F)` (the group of `g` with `g L_i = L_i` for all lattices `L_i` of the chain),
`iwahoriRotation hπ m` is the matrix `ζ` with ones on the superdiagonal and `π` in the lower left
corner, and `IsShiftPeriodic B s t` says that translating coordinates by `s` (modulo `n`, with the
wrap-around factor `π`) moves the blocks of `B` by `t`. From `RepeatedBlockShape`,
`repeatShape α e n hN` (written `α^e`) repeats the blocks of a shape `α` of `s'` `e` times, where
`hN : e s' = n`. The Library's `CriticalDerived.Shifts L d x` says that the automorphism `x` maps
each lattice `L_i` of a chain `L` onto `L_{i+d}`. When a field `E ⊇ F` acts `F`-linearly on `F^n`,
`subfieldUnits F E (F^n) δ` is multiplication by `δ ∈ E^×`; `subfieldIntegerUnits` and
`subfieldIntegerUnit` view units and nonzero elements of the integer ring of `E` in `E^×`.

## Statement

`ParahoricRotationCosetStatement` (universes of `F` and `E`) is the conjunction of the following,
where `B` is shift-periodic with translation `s ≤ n` and block shift `t`, and `ν ∈ ℤ`:

1. for `x ∈ GL_n(F)`, `ζ^{-ν s} x ∈ J0 F (blkOf B)` if and only if `x` shifts
   `compositionChain hπ B` by `ν t` (`mem_coset_iff_shifts`);
2. for `u ∈ J0 F (blkOf B)` and `x ∈ GL_n(F)`, `ζ^{-ν s} u^{-1} x u ∈ J0 F (blkOf B)` if and only
   if `ζ^{-ν s} x ∈ J0 F (blkOf B)` (`conj_mem_coset_iff`);
3. if `E/F` is finite with ramification index `e`, acting `F`-linearly on `F^n`, `α` is a block
   shape of `s'` with `e s' = n`, and `E^×` normalizes `compositionChain hπ α^e`, then for a
   uniformizer `ϖ_E` of `E`, a unit `b` and `ν ∈ ℤ`, `δ = b ϖ_E^ν` shifts that chain by `ν t'`,
   `t'` the number of blocks of `α` (`shifts_subfieldUnits_repeatShape`);
4. if a field `E` acts `F`-linearly on `F^n` and `δ ∈ E^×` shifts `compositionChain hπ B` by
   `ν t`, then for `γ' ∈ GL_n(F)`, an `E`-linear automorphism `g'` of `F^n`, `u ∈ J0 F (blkOf B)`
   and `g ∈ GL_n(F)` with `g = g' u`, one has `ζ^{-ν s} g^{-1} (δ γ') g ∈ J0 F (blkOf B)` if and
   only if `g'^{-1} γ' g' ∈ J0 F (blkOf B)` (`conj_mem_coset_iff_of_linearEquiv`; `g'` also
   denotes its matrix).

The module also proves `shifts_iwahoriRotation_zpow` (`ζ^{ν s}` shifts `compositionChain hπ B`
by `ν t`), `mem_J0_of_shifts_zero` (an element shifting the chain by `0` lies in
`J0 F (blkOf B)`), `conj_mul_mem_coset_iff` (part 2 for `g = g' u`), `scalar_mul_mem_coset_iff`
(if `δ` shifts the chain by `ν t`, then `ζ^{-ν s} δ z ∈ J0 F (blkOf B)` if and only if
`z ∈ J0 F (blkOf B)`) and `commute_subfieldUnits_ofLinearEquiv` (`E`-linear automorphisms commute
with multiplication by `δ`).

## Proof

Part 1. By `shifts_rotationUnit_pow` of `CyclicInductionParahoricSupport`, `ζ^s` shifts the chain
by `t`, so `ζ^{ν s} = (ζ^s)^ν` shifts it by `ν t` (`Shifts.zpow`). If `u = ζ^{-ν s} x` lies in
`J0 F (blkOf B)`, it shifts the chain by `0` (`shifts_toLin_of_mem_J0`), and `x = ζ^{ν s} u` shifts
it by `ν t` (`Shifts.mul`). Conversely, if `x` shifts it by `ν t`, then `ζ^{-ν s} x` shifts it by
`0`, so it and its inverse lie in the order of the chain; by the Library's
`mem_unitFiltration_zero` and `toLin_mem_unitFiltration_zero_compositionChain_iff` of
`CompositionParahoric` it lies in `J0 F (blkOf B)`.

Part 2. By part 1 both sides say that an element shifts the chain by `ν t`. Since `u` and `u^{-1}`
shift by `0`, `x` shifts by `ν t` if and only if `u^{-1} x u` does.

Part 3. Since `E^×` normalizes the chain `L` of `α^e`, `δ` lies in its stabilizer with shift the
Library's `fieldShift` of `δ` (`Shifts.of_stabilizer`). By `fieldShift_eq_mul_of_factorization`
this shift is `ν` times that of `ϖ_E`, which is the period of `L` as a chain over the integers of
`E` (`subfieldChain_period_eq_shift`). That period times `e` is the period of `L`, the number
`e t'` of blocks of `α^e` (`subfieldChain_period_mul_ramification` of `SubfieldChainConjugacy`),
so it equals `t'`.

Part 4. With `G'` the matrix of `g'`, `g = G' u`, and by part 2 (`conj_mul_mem_coset_iff`) the
condition on `g` is the condition on `G'^{-1} (δ γ') G'`. As `G'` commutes with `δ`, this element
is `δ · G'^{-1} γ' G'`. Since `δ` shifts the chain by `ν t`, `ζ^{-ν s} δ z` lies in
`J0 F (blkOf B)` if and only if `z` shifts the chain by `0` (part 1 and `Shifts.mul` with
`δ^{-1}`), that is, if and only if `z ∈ J0 F (blkOf B)` (`scalar_mul_mem_coset_iff`).

## Relation to the source

Waldspurger (IV 1) defines, for `e ≥ 1` dividing `n`, `α ∈ P(n/e)` and `d ∈ ℤ`, the function
`f^{d,e}_α` as the characteristic function of `ζ^{dn/e} I_{α^e}` divided by `mes(I_{α^e})`, and
remarks that `ζ^{n/e}` normalizes `I_{α^e}`. With `B = α^e`, `s = n/e` and `t` the number of
blocks of `α` (`isShiftPeriodic_repeatShape`), part 1 describes the coset `ζ^{dn/e} I_{α^e}` as
the set of `x` with `x L^{α^e}_i = L^{α^e}_{i + d t}` for all `i`, which is how Waldspurger
describes this set in the proof of lemma IV 3 (printed p. 864). This module does not define
`f^{d,e}_α` or any measure.

Lemma VI 4 keeps the situation of VI 1 (a finite extension `F'/F` of ramification index `e` and
residue degree `f`, `n' = n / ef`, `G' = GL(n', F')`), puts `r' = r / gcd(r, f)` (`r` the order of
the unramified character `ε`), assumes that `r'` divides `n'`, and puts `m' = n' / r'`,
`H' = GL(m', EF')` and `ε' = ε ∘ N_{F'/F}`. It takes `δ ∈ F'^×` that is `F'/F`-cuspidal,
`γ' ∈ I^1_{G'}` and `α ∈ P(n/e)`, assumes `gcd(e, p) = 1` (`p` the residue characteristic), puts
`γ = δ γ'` and `d = v_{F'}(δ)`, and assumes moreover that `γ` lies in the image of `H'` and that
`i_{F'/F}(γ)` is regular semisimple. It asserts
`I^ε_G(f^{d,e}_α, i_{F'/F}(γ)) = I^{ε'}_{G'}(f^0_{α'}, γ')` if `α = f α'` with `α' ∈ P(n')`, and
`0` otherwise. The proof fixes `h ∈ G` with `v_F(det h) ∈ r ℤ` such that `ψ = h ψ_{F'/F}` is
compatible with the lattice chains; the condition on `det h` makes `ε(det h) = 1`, so the change
of variables `g ↦ h g` turns the integral into that of `g ↦ ε(det g) f^{d,e}_α(g^{-1} i_ψ(γ) g)`
over `T_ψ \ G`. By lemma VI 3 (whose hypotheses are the compatibility of `ψ`, `gcd(e, p) = 1`, the
cuspidality of `δ` and `γ' ∈ I^1_{G'}`) this integrand vanishes outside `i_ψ(G') I_{α^e}`, and it
vanishes identically unless `α = f α'`. In that case the proof writes the integral as a sum over
representatives `g ∈ G'` of the double cosets `T_ψ i_ψ(g) I_{α^e}`, whose term at `g` is
`mes(T_ψ \ T_ψ i_ψ(g) I_{α^e}) · f^{d,e}_α(i_ψ(g^{-1} γ g)) · ε(det_G(i_ψ(g)))`; it then compares
the volumes, the test values and the weights with those of `G'` (printed p. 886) and uses that `δ`
is central in `G'`. Parts 2–4 are the pointwise facts behind this step, with `F' = E` acting on `F^n` and
`B = α^e`: the integrand is right-invariant under `I_{α^e}` (part 2); `δ` shifts the chain
`L^{α^e}` by `d t` when `F'^×` normalizes it (part 3, with `ν = d`); and at `g = g' u`, with `g'`
`E`-linear and `u ∈ I_{α^e}`, the integrand is nonzero if and only if `g'^{-1} γ' g' ∈ I_{α^e}`
(part 4). The module does not identify `I_{α^e} ∩ i_ψ(G')` with the parahoric subgroup
`I_{α',G'}` of `G'`, and does not prove the measure computations or the resulting orbital
integral identity of VI 4.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), IV 1 (the functions `f^{d,e}_α` and the normalization of
`I_{α^e}` by `ζ^{n/e}`, printed p. 862), IV 3 (description of `ζ^{dn/e} I_{α^e}` by lattices,
printed p. 864) and VI 4 (the lemma and its proof, printed pp. 885–886).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
