# Proof of the stable Casimir proposition (Mœglin–Waldspurger IX.2.2)

This module proves `StableCasimirPropositionStatement` of
[StableCasimir](StableCasimir.md) as `stableCasimirProposition`, the conjunction of

- `casimirDecomposition : CasimirDecompositionStatement`, the identity (4)
  `C_R = ∑_{q ∈ Z_J / Z_R} i(R, q) SC_{R(q)}` for every `R ⊇ J`, and
- `stableCasimir : StableCasimirStatement`, the Proposition at the level of functions: the
  recursion IX.2.1 (1) with `δ^{G_R}_M(δ, Ω)` replaced by `C_R` is solved by `SC_R`.

The notation is that of [StableCasimir](StableCasimir.md): `Z_R = dualFixedCentre P θ R`,
`R(s) = endoscopicRootSet P R s`, `i(R, s) = endoscopicIndex P θ R s`,
`k_R(i) = stableRootIndex P θ J R i`, `a_R = dualSplitRank P θ R`, `C_R` and `SC_R` the functions
`innerCasimirFunction` and `stableCasimirFunction`. The route is the one of the section "Why they
hold" there, which follows MW, vol. 2, pp. 1006–1007, but works with the groups of characters
instead of MW's identification `Z(M̂)^Γ / Z(Ĝ)^Γ ≅ ℂˣ`. All helper results are in the namespace
`Langlands.Stabilization.Local.Archimedean.StableCasimir`.

## Lattices and characters

`corootLattice P θ R` is the `ℤ`-submodule `N_R = ∑_{i ∈ R} ℤ α_i^∨ + (θ - 1) Y` of `Y`, so that
`a_R` is by definition the rank of `Y / N_R` (`dualSplitRank_eq`, by `rfl`). For a character
`s : Multiplicative Y →* ℂˣ`, `charKer s` is its kernel as a submodule of `Y`, and
`mem_dualFixedCentre_iff` says `s ∈ Z_R ↔ N_R ≤ ker s`. From this, `R' ⊆ R` gives `N_{R'} ≤ N_R`
(`corootLattice_mono`) and `Z_R ≤ Z_{R'}` (`dualFixedCentre_anti`).

- `mem_of_forall_charKer` (characters separate points): if every character trivial on `N` is
  trivial at `z`, then `z ∈ N`. If `z ∉ N`, its image in `Y / N` is nonzero, and the Library lemma
  `Langlands.Stabilization.Elliptic.DualRealization.exists_char_ne_one` gives a character `t` of
  `Y / N` with `t(z) ≠ 1`; composing `t` with `Y → Y / N` gives a character trivial on `N` and
  nontrivial at `z`.
- `finrank_quotient_eq` (rank additivity): for `N' ≤ N`,
  `rk(Y / N') = rk(Y / N) + rk(N / N')`, where `N / N'` is the image of `N` in `Y / N'`. This is
  `Submodule.finrank_quotient_add_finrank` in `Y / N'` combined with the third isomorphism theorem
  `Submodule.quotientQuotientEquivQuotient`.

## Ellipticity and finiteness of the root kernels

- `dualSplitRank_eq_of_relIndex_ne_zero` (step 1 of "Why they hold"): for `R' ⊆ R`, if `Z_R` has
  finite index `m ≠ 0` in `Z_{R'}`, then `a_{R'} = a_R`. Every `s ∈ Z_{R'}` has `s^m ∈ Z_R`
  (`Subgroup.pow_relIndex_mem`; the character group is commutative, so `Z_R` is normal). Hence for
  `y ∈ N_R` every character trivial on `N_{R'}` is trivial at `m • y`, and `m • y ∈ N_{R'}` by
  separation of points. So `N_R / N_{R'}` is torsion, its rank is `0`
  (`Module.finrank_eq_zero_iff`), and rank additivity gives the equality.
- `relIndex_ne_zero_of_smul_mem`: if every coroot `α_r^∨`, `r ∈ R`, has a nonzero multiple
  `m_r • α_r^∨ ∈ N_{R'}`, then `Z_R` has finite index in `Z_{R'}`. The homomorphism
  `Z_{R'} → (R → ℂˣ)`, `s ↦ (s(α_r^∨))_r`, has kernel `Z_R` (inside `Z_{R'}`), and its image lies
  in the finite product of the groups of `m_r`-th roots of unity; the index is the order of the
  image (`Subgroup.index_ker`).
- `exists_smul_mem_insert`: let `a_J = a_R + 1`, `J ⊆ R`, `i ∈ R ∖ J` and `r ∈ R`. By rank
  additivity the image `W` of `N_R` in `Y / N_J` has rank `1`, so the images of `α_r^∨` and `α_i^∨`
  in `W` are linearly dependent over `ℤ` (`LinearIndependent.fintype_card_le_finrank`,
  `LinearIndependent.pair_iff`): `a α_r^∨ + b α_i^∨ ∈ N_J` with `(a, b) ≠ (0, 0)`. By
  `IsLeviRootSet P θ J`, no nonzero multiple of `α_i^∨` lies in `N_J`, since otherwise `α̂_i` would
  have finite order on `Z_J` and `i ∈ J`; hence `a ≠ 0`, and `a α_r^∨` lies in
  `N_{J ∪ {i}} ⊇ N_J + ℤ α_i^∨`. Taking `|a|` gives the nonzero multiple.
- `stableRootIndex_ne_zero` (step 2): under the same hypotheses
  `k_R(i) = [Z_{J ∪ {i}} : Z_R]` is nonzero, by the two previous results.
- `endoscopic_term`: let `s ∈ Z_J` with `α̂_i(s) = 1`, `i ∈ R ∖ J`, and `a_J = a_R + 1`. Then
  `J ∪ {i} ⊆ R(s) ⊆ R`, so `Z_R ≤ Z_{R(s)} ≤ Z_{J ∪ {i}}`, and multiplicativity of the index
  (`Subgroup.relIndex_mul_relIndex`) gives
  `k_R(i) = [Z_{R(s)} : Z_R] · k_{R(s)}(i)`. Since `k_R(i) ≠ 0`, the index `[Z_{R(s)} : Z_R]` is
  nonzero, so `a_{R(s)} = a_R` by ellipticity, that is, `G'(s)` also has `d = 1`; and in `ℂ`
  `i(R, s) · k_{R(s)}(i)⁻¹ = [Z_{R(s)} : Z_R]⁻¹ k_{R(s)}(i)⁻¹ = k_R(i)⁻¹`.

## Counting the classes in a root kernel

`rootKernelClasses P θ J R i` is the set of classes `q ∈ Z_J / Z_R` with `α̂_i(q.out) = 1`.
`card_rootKernelClasses` shows that for `i ∈ R` it has `k_R(i)` elements: the map
`Z_{J ∪ {i}} → Z_J / Z_R` induced by the inclusion has kernel `Z_R` and image exactly
`rootKernelClasses P θ J R i`. For the image, a class `q` of an element `x ∈ Z_{J ∪ {i}}` has
`q.out = x · h` with `h ∈ Z_R` (`QuotientGroup.mk_out_eq_mul`), and `α̂_i(h) = 1` because
`i ∈ R`; conversely, if `α̂_i(q.out) = 1` then `q.out ∈ Z_{J ∪ {i}}`. The number of classes is the
index `[Z_{J ∪ {i}} : Z_R] = k_R(i)`. When `a_J = a_R + 1` and `i ∈ R ∖ J` the set is finite
(`rootKernelClasses_finite`), since its cardinality `k_R(i)` is nonzero.

## The identity (4)

`decompositionSummand P θ J R δ H q` is the summand `i(R, q.out) · SC_{R(q.out)}` of (4).

- If `a_J ≠ a_R + 1`, every summand vanishes (`decompositionSummand_eq_zero`): either the index
  `[Z_{R(q.out)} : Z_R]` is `0`, so `i(R, q.out) = 0`, or ellipticity gives
  `a_{R(q.out)} = a_R`, so `SC_{R(q.out)} = 0`. Since `C_R = 0` as well, (4) holds.
- If `a_J = a_R + 1`, write, for `q` and `i ∈ ι`, `decompositionTerm P θ J R δ H q i` for
  `-k_R(i)⁻¹ |H(α_i)| (1 - α_i(δ))⁻¹ (1 - α_i(δ)⁻¹)⁻¹` if `i ∈ R ∖ J` and `q` lies in
  `rootKernelClasses P θ J R i`, and `0` otherwise. `decompositionSummand_eq_sum` shows that the
  summand of `q` is `∑_i decompositionTerm q i`: the roots of `R(q.out) ∖ J` are the `i ∈ R ∖ J`
  with `q ∈ rootKernelClasses P θ J R i`; for those `i`, `endoscopic_term` gives the factor
  `i(R, q.out) k_{R(q.out)}(i)⁻¹ = k_R(i)⁻¹`, and if `a_J ≠ a_{R(q.out)} + 1` there is no such `i`
  by the first part of `endoscopic_term`, so both sides vanish.
  `finsum_decompositionTerm` sums over `q` for fixed `i ∈ R ∖ J`: the term is the constant
  `-k_R(i)⁻¹ |H(α_i)| (…)` on the `k_R(i)` classes of `rootKernelClasses P θ J R i` and `0`
  elsewhere (`finsum_ite_mem`, `card_rootKernelClasses`), so the sum is
  `-|H(α_i)| (1 - α_i(δ))⁻¹ (1 - α_i(δ)⁻¹)⁻¹`, the term of `i` in `C_R`; this is MW's coefficient
  identity (5). For fixed `i` the support in `q` is finite (`decompositionTerm_finite_support`),
  so the two sums may be exchanged (`finsum_sum_comm`), and (4) follows
  (`casimirDecomposition_eq`, after rewriting the sums over `R ∖ J` as sums over the finite type
  `ι` by `finsum_mem_diff_eq_sum`).

`decompositionSummand_finite_support` shows that the sum in (4) has finite support: for
`a_J = a_R + 1` the support is contained in the finite union over `i` of the supports of
`decompositionTerm · i`, and otherwise it is empty. `casimirDecomposition` is
`casimirDecomposition_eq`.

## The Proposition

`stableCasimir` proves `Sδ(R) = SC_R` for `R ∈ 𝓡` by strong induction on `R.ncard`.

- `decompositionSummand_one`: the summand of the class `1` is `SC_R`, because `(1).out ∈ Z_R`, so
  `R((1).out) = R` and `i(R, (1).out) = [Z_R : Z_R]⁻¹ = 1` (`Subgroup.relIndex_self`).
- `endoscopicRootSet_ssubset`: for `q ≠ 1`, `R(q.out)` is a proper subset of `R`, since
  `R(q.out) = R` would put `q.out` in `Z_R`, that is `q = 1`.

For `R ∈ 𝓡` and `q ≠ 1`, `R(q.out) ∈ 𝓡` by the stability hypothesis and `R(q.out)` has fewer
elements than `R` (`Set.ncard_lt_ncard`), so by induction `Sδ(R(q.out)) = SC_{R(q.out)}`, and the sum
in the recursion is the sum of `decompositionSummand q` over `q ≠ 1`. By (4) for `R` and the
splitting `∑_q = (term at q = 1) + ∑_{q ≠ 1}` (`add_finsum_cond_ne`, using the finite support), the
recursion `Sδ(R) = C_R - ∑_{q ≠ 1} …` becomes `Sδ(R) = SC_R`.
