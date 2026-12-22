# The Killing form pairs opposite nonzero cocharacter weights

The module `Langlands.Endoscopy.Weighted.InvariantWeightPairingProof` proves
`GradedNilpotent.InvariantWeightPairingStatement` (module
`Langlands.Endoscopy.Weighted.InvariantWeightPairing`) as the theorem
`GradedNilpotent.invariantWeightPairing`. The form it supplies is the Killing form
`κ(x, y) = tr(ad x ∘ ad y)` of `𝔤 = Lie(G)(k)` (Mathlib's `killingForm k 𝔤`, the trace form
`LieModule.traceForm k 𝔤 𝔤`).

Symmetry is `LieModule.traceForm_comm` and the identity `κ(⁅x, a⁆, b) = -κ(a, ⁅x, b⁆)` is
`LieModule.traceForm_apply_lie_apply'`. The work is the third property: a vector `a` of
`ν`-weight `w ≠ 0` with `κ(a, 𝔤(-w)) = 0` is zero.

## Route

1. Over `k`, the weight spaces of `ν` decompose `𝔤`, and `κ` pairs the weights `w` and `v`
   trivially unless `w + v = 0`. So `a` is orthogonal to all of `𝔤`.
2. Let `K` be an algebraic closure of `k`. Extension of scalars `𝔤 → Lie(G_K)(K)`
   (`Lie.kernelFieldExtension`) is injective, sends `a` into the weight space of weight `w` of
   the base-changed cocharacter `ν_K`, and sends `a` into the radical of the Killing form of
   `Lie(G_K)(K)`, since that form is the scalar extension of `κ` through
   `K ⊗_k 𝔤 ≅ Lie(G_K)(K)`.
3. `ν_K` factors through a maximal split torus `A → G_K`, which is a maximal torus because `K`
   is separably closed, and `(G_K, A)` has a root datum `P`. The weight space of weight `w` of
   `ν_K` is the sum of the `A`-weight spaces `𝔤_χ` with `⟨χ, ν_K⟩ = w`. Since `w ≠ 0`, the
   nonzero ones among them are root spaces.
4. Each root space `𝔤_α` is a line, and there are `e ∈ 𝔤_α`, `f ∈ 𝔤_{-α}` whose bracket is the
   coroot vector `H_α`, with `2 κ(e, f) = κ(H_α, H_α) = (α^∨, α^∨) = ∑_β ⟨β, α^∨⟩²`. The rank of
   the character lattice of `A` is at most `N`, by the split rank hypothesis. Under
   `WaldspurgerGood N (ringChar k)` this integer does not vanish in `K`, so `κ(e, f) ≠ 0`.
5. A vector in a sum of such lines that lies in the radical of `κ` is zero. So the image of `a`
   is zero, and `a = 0` by injectivity.

## Contents

* `InvariantWeightPairingProof.eq_zero_of_mem_iSup_of_killingForm_eq_zero` (linear algebra over
  a field `K`, for a finite-dimensional Lie algebra `L`). Let `L = ⨁_{a ∈ Λ} V a` be an
  internal direct sum with `⁅V a, V b⁆ ⊆ V (a + b)`, and `S ⊆ Λ` a set of indices such that each
  `V a`, `a ∈ S`, is a line containing some `e` that pairs nontrivially under the Killing form
  with some `f ∈ V (-a)`. A vector of `⨆_{a ∈ S} V a` in the radical of the Killing form is
  zero.

  Proof: write `x = ∑ g_b` with `g_b ∈ V b` and `g_b = 0` for `b ∉ S`. For `a ∈ S` and
  `f ∈ V (-a)`, the Killing form vanishes on `V b × V (-a)` unless `b = a`
  (`Langlands.Algebra.WeightKilling.killingForm_eq_zero_of_add_ne_zero`), so
  `κ(g_a, f) = κ(x, f) = 0`. Writing `g_a = c e` in the line `V a` and taking the `f` with
  `κ(e, f) ≠ 0` gives `c = 0`. So every component vanishes.

* `InvariantWeightPairingProof.killingForm_eq_zero_of_mem_weightSpace` (step 1). For a
  cocharacter `ν` of a group scheme `G` over a field `k` (affine and locally of finite type), a
  vector `a ∈ 𝔤(w)` with `κ(a, b) = 0` for all `b ∈ 𝔤(-w)` satisfies `κ(a, y) = 0` for every
  `y`. The `ν`-weight spaces form an internal direct sum
  (`isInternal_weightSpace_of_isSplitTorus` for the split torus `G_m`). Decompose `y` into
  characters `χ` of `G_m`: the component with `w + χ = 0` lies in `𝔤(-w)`, and the others pair
  trivially with `a` by `killingForm_eq_zero_of_add_ne_zero`, the bracket being additive in
  weights (`Lie.lie_mem_weightSpace_add`).

* `InvariantWeightPairingProof.eq_zero_of_mem_weightSpace_of_killingForm_eq_zero` (steps 3–5
  over a field). Let `G` be connected reductive, `i : T → G` a split maximal torus with root
  datum `P`, and assume `(α_r^∨, α_r^∨) ≠ 0` in `k` for every coroot. If `x` lies in the weight
  space of weight `w ≠ 0` of the cocharacter `λ ≫ i`, `λ` a cocharacter of `T`, and in the
  radical of the Killing form, then `x = 0`. It applies the first lemma to the `T`-weight
  decomposition (`isInternal_weightSpace_of_isSplitTorus`) with `S` the set of roots of `i`.
  Root spaces are lines (`SplitKillingForm.finrank_weightSpace_root`). The pair `e, f` is
  `SplitKillingForm.exists_rootPair`, and `κ(e, f) ≠ 0` follows from
  `SplitKillingForm.killingForm_corootVector_self` and
  `SplitKillingForm.killingForm_corootVector_eq_two_mul`. Finally `x` lies in
  `⨆_{⟨χ, λ⟩ = w} 𝔤_χ` (`weightSpace_cocharacter_eq_iSup`). In that sum every nonzero `𝔤_χ` has
  `χ ≠ 0`, since `⟨0, λ⟩ = 0 ≠ w`, so `χ` is a root.

* `InvariantWeightPairingProof.kernelFieldExtension_mem_weightSpace` (part of step 2). For a
  field extension `K / k`, extension of scalars carries `𝔤(m)` into the weight space of weight
  `m` of `Dynamic.baseChangeCocharacter (algebraBaseMap k K) ν`
  (`Langlands.GroupScheme.weightSpace_baseChange_mem`, then `weightSpace_le_comp` along the
  identification of `G_{m,K}` with the base change of `G_{m,k}`, under which the base change of
  `t ↦ t^m` is `t ↦ t^m`). The two local instances before it record that the base change of an
  affine, locally finite type group scheme is again affine and locally of finite type.

* `InvariantWeightPairingProof.killingForm_kernelFieldExtension_eq_zero` (part of step 2). If
  `κ(a, ·) = 0` on `Lie(G)(k)`, then the Killing form of `Lie(G_K)(K)` vanishes on the image of
  `a` against everything. Through the Lie algebra isomorphism
  `AdBaseChange.baseChangeLieEquiv : K ⊗_k 𝔤 ≅ Lie(G_K)(K)`, which sends `1 ⊗ a` to the image of
  `a` (`AdBaseChange.baseChangeVector_eq_kernelFieldExtension`), the Killing form is preserved
  (`LieAlgebra.killingForm_of_equiv_apply`), and the trace form of `K ⊗_k 𝔤` is the scalar
  extension of that of `𝔤` (`LieModule.traceForm_baseChange`). On pure tensors,
  `κ_K(1 ⊗ a, c ⊗ z) = c κ(a, z) = 0` (`LinearMap.BilinForm.baseChange_tmul`), and the general
  case follows by additivity.

* `GradedNilpotent.invariantWeightPairing : InvariantWeightPairingStatement`. It takes
  `B = killingForm k 𝔤`. For the third property it uses step 1, then the two base-change
  lemmas over `K = AlgebraicClosure k`, where `G_K` is connected reductive
  (`IsConnectedReductive.baseChange_toAlgebraicClosure`). The cocharacter `ν_K` factors as
  `ν' ≫ i` through a maximal split torus `i : A → G_K`
  (`exists_maximalSplitTorus_through_cocharacter`), maximal since tori over the separably
  closed field `K` are split (`toriAreSplit_of_isSepClosed`). `rootDatumExistence` gives the
  root datum `P`. For an isomorphism `A ≅ G_m^I`, the character lattice of `A` is free of rank
  `|I|`, and `|I|` is at most the split rank of `G_K` and hence at most `N`. Since
  `ringChar k = ringChar K`,
  `WaldspurgerCorootLength.intCast_corootForm_coroot_ne_zero` gives `(α_r^∨, α_r^∨) ≠ 0` in
  `K`. The previous lemma then shows that the image of `a` is zero, and
  `Lie.kernelFieldExtension_injective` gives `a = 0`.

The module raises `maxHeartbeats` to `1000000` for the two weight space lemmas and the main
theorem, and `maxRecDepth` to `8192` for the main theorem. Only the standard axioms
`propext`, `Classical.choice` and `Quot.sound` are used.

## Origin

Jantzen, *Nilpotent Orbits in Representation Theory* (source
`jantzen-2004-nilpotent-orbits-lie-theory`), Lemma 5.7, pp. 52–53, uses a nondegenerate
invariant form. The proof of Proposition 5.8, p. 53, discusses Killing and trace forms for
particular classes of groups. The argument here is the standard computation of the Killing
form on opposite root spaces of a split reductive Lie algebra,
`2 κ(e_α, e_{-α}) = (α^∨, α^∨)` for `⁅e_α, e_{-α}⁆ = H_α`. The coroot square lengths are controlled by `WaldspurgerGood`. Only
nonzero weights are claimed, because `κ` vanishes on the centre.
