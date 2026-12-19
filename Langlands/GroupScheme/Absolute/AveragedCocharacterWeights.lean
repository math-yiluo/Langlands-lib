import Langlands.GroupScheme.Absolute.RegularCocharacterWeights
import Langlands.GroupScheme.Rational.RootSupportFiniteness
import Langlands.GroupScheme.Lie.Functoriality

/-! # Averaging a cocharacter over a torus automorphism compatible with an automorphism of `G`

Let `j : T ⟶ G` be a homomorphism from a split torus, `σ` an automorphism of `G` and `β` an
automorphism of `T` with `β ≫ j = j ≫ σ`. The differential `dσ` of `σ` sends the weight space of
a character `ψ` into the weight space of `β⁻¹ ≫ ψ`, so `ψ ↦ β⁻¹ ≫ ψ` permutes the finite set of
characters with a nonzero weight space. Averaging a cocharacter `ν` over a period `N` of this
permutation, `μ = ∑_{i < N} ν ≫ β⁻ⁱ`, gives a cocharacter whose weights are constant on the orbits
of the permutation, so `dσ` preserves every weight space of `𝔾_m` acting through `μ ≫ j`.
Moreover, a `dσ`-stable subspace containing the nonnegative weight spaces of `ν` contains the
weight-zero space of `μ`.

The statement is a lattice-theoretic form of the remark in R. Steinberg, *Endomorphisms of
linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968), proof of Lemma 7.3 (printed p. 50),
that an automorphism fixing a maximal torus permutes the roots in orbits; the averaging of a
cocharacter over these orbits is not in that source. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]

/-- An injective linear endomorphism of a finite-dimensional space that maps a subspace into
itself also reflects membership in it. -/
theorem mem_of_injective_of_apply_mem {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (D : V →ₗ[k] V) (hD : Function.Injective D) (W : Submodule k V)
    (hW : ∀ X ∈ W, D X ∈ W) {X : V} (hX : D X ∈ W) : X ∈ W := by
  have hinj : Function.Injective (D.restrict hW) := by
    intro a b h
    exact Subtype.ext (hD (congrArg Subtype.val h))
  obtain ⟨Y, hY⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨D X, hX⟩
  have hYX : D Y = D X := congrArg Subtype.val hY
  rw [← hD hYX]
  exact Y.2

/-- The differential of `σ` sends the weight space of `ψ` for `j` into the weight space of
`β⁻¹ ≫ ψ`, when `β ≫ j = j ≫ σ`. -/
theorem targetMapLinear_mem_weightSpace_inv_comp
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (j : T.toGrp ⟶ G) (σ : G ⟶ G) (β : T ⟶ T) [IsIso β]
    (hβ : CommGroupScheme.groupHom β ≫ j = j ≫ σ) {ψ : characterLattice T}
    {X : Additive (lieKernel G k)} (hX : X ∈ weightSpace j ψ) :
    Lie.targetMapLinear σ k X ∈ weightSpace j (inv β ≫ ψ) := by
  have h1 := lieKernelHomLinear_mem_weightSpace σ j ψ hX
  rw [← hβ] at h1
  have h2 := weightSpace_le_comp (inv β) (CommGroupScheme.groupHom β ≫ j) ψ h1
  have h3 : CommGroupScheme.groupHom (inv β) ≫ CommGroupScheme.groupHom β ≫ j = j := by
    rw [← Category.assoc]
    change CommGroupScheme.groupHom (inv β ≫ β) ≫ j = j
    rw [IsIso.inv_hom_id]
    exact Category.id_comp j
  rwa [h3] at h2

/-- Pairing with a cocharacter composed with `β⁻¹` is pairing the character composed with
`β⁻¹`, iterated. -/
theorem latticePairing_iterate_comp_inv
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (β : T ⟶ T) [IsIso β] (i : ℕ)
    (χ : characterLattice T) (ν : cocharacterLattice T) :
    latticePairing T χ ((fun ν' : cocharacterLattice T => ν' ≫ inv β)^[i] ν) =
      latticePairing T ((fun χ' : characterLattice T => inv β ≫ χ')^[i] χ) ν := by
  induction i generalizing χ with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ← ih]
    simp only [latticePairing_apply, Category.assoc]

/-- **Averaged cocharacter.** Let `j : T ⟶ G` be a homomorphism from a split torus, `σ` an
automorphism of `G` and `β` an automorphism of `T` with `β ≫ j = j ≫ σ`. For every cocharacter
`ν` of `T` there is a cocharacter `μ` such that the differential of `σ` preserves every weight
space of `𝔾_m` acting through `μ ≫ j`, and such that every `dσ`-stable subspace `𝔟` of the Lie
algebra containing the nonnegative weight spaces of `ν ≫ j` contains the weight-zero space of
`μ ≫ j`. -/
theorem exists_cocharacter_weightSpace_stable
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hT : IsSplitTorus T.toGrp) (j : T.toGrp ⟶ G) (σ : G ⟶ G) [IsIso σ] (β : T ⟶ T) [IsIso β]
    (hβ : CommGroupScheme.groupHom β ≫ j = j ≫ σ) (ν : cocharacterLattice T) :
    ∃ μ : cocharacterLattice T,
      (∀ (n : ℤ) X, X ∈ weightSpace (CommGroupScheme.groupHom μ ≫ j) (Gm.powerHom _ n) →
        Lie.targetMapLinear σ k X ∈ weightSpace (CommGroupScheme.groupHom μ ≫ j) (Gm.powerHom _ n)) ∧
      ∀ 𝔟 : Submodule k (Additive (lieKernel G k)),
        (∀ X ∈ 𝔟, Lie.targetMapLinear σ k X ∈ 𝔟) →
        (∀ n : ℕ, weightSpace (CommGroupScheme.groupHom ν ≫ j) (Gm.powerHom _ (n : ℤ)) ≤ 𝔟) →
        weightSpace (CommGroupScheme.groupHom μ ≫ j) (Gm.powerHom _ 0) ≤ 𝔟 := by
  classical
  have := Lie.finiteDimensional_lieKernel G
  set D : Additive (lieKernel G k) →ₗ[k] Additive (lieKernel G k) := Lie.targetMapLinear σ k
    with hDdef
  have hDinj : Function.Injective D := by
    have hσ : σ.hom.hom ≫ (inv σ).hom.hom = 𝟙 _ := by
      rw [← Grp.comp_hom_hom, IsIso.hom_inv_id]
      rfl
    intro X Y h
    have h' := congrArg (Lie.targetMapLinear (inv σ) k) h
    apply Additive.toMul.injective
    apply Subtype.ext
    have hv := congrArg (fun Z => Z.toMul.val) h'
    simp only [hDdef, lieKernelHomLinear_val, Category.assoc, hσ, Category.comp_id] at hv
    exact hv
  -- The action of `β⁻¹` on characters.
  let f : characterLattice T → characterLattice T := fun χ => inv β ≫ χ
  have hfD : ∀ (i : ℕ) {ψ : characterLattice T} {X : Additive (lieKernel G k)},
      X ∈ weightSpace j ψ → (⇑D)^[i] X ∈ weightSpace j (f^[i] ψ) := by
    intro i
    induction i with
    | zero => intro ψ X hX; exact hX
    | succ i ih =>
      intro ψ X hX
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact targetMapLinear_mem_weightSpace_inv_comp j σ β hβ (ih hX)
  -- The finite weight support is permuted by `f`.
  let S : Set (characterLattice T) := {χ | weightSpace j χ ≠ ⊥}
  have hSfin : S.Finite := hT.finite_weightSupport j
  have : Finite S := hSfin.to_subtype
  have hmaps : ∀ χ ∈ S, f χ ∈ S := by
    intro χ hχ
    obtain ⟨X, hX, hX0⟩ := (Submodule.ne_bot_iff _).1 hχ
    show weightSpace j (f χ) ≠ ⊥
    rw [Submodule.ne_bot_iff]
    refine ⟨D X, targetMapLinear_mem_weightSpace_inv_comp j σ β hβ hX, ?_⟩
    intro h0
    exact hX0 (hDinj (h0.trans (map_zero D).symm))
  let fS : S → S := fun χ => ⟨f χ.1, hmaps χ.1 χ.2⟩
  have hfS : Function.Injective fS := by
    intro a b h
    exact Subtype.ext ((cancel_epi (inv β)).1 (congrArg Subtype.val h))
  let p : Equiv.Perm S := Equiv.ofBijective fS (Finite.injective_iff_bijective.mp hfS)
  set N := orderOf p with hNdef
  have hN : 0 < N := orderOf_pos p
  have hpow : ∀ (n : ℕ) (χ : S), ((p ^ n) χ).1 = f^[n] χ.1 := by
    intro n
    induction n with
    | zero => intro χ; rfl
    | succ n ih =>
      intro χ
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]
      rfl
  have hper : ∀ χ ∈ S, f^[N] χ = χ := by
    intro χ hχ
    have h := hpow N ⟨χ, hχ⟩
    rw [hNdef, pow_orderOf_eq_one, Equiv.Perm.one_apply] at h
    exact h.symm
  -- The averaged cocharacter.
  let μ : cocharacterLattice T :=
    ∑ i ∈ Finset.range N, (fun ν' : cocharacterLattice T => ν' ≫ inv β)^[i] ν
  have hμ : ∀ χ : characterLattice T,
      latticePairing T χ μ = ∑ i ∈ Finset.range N, latticePairing T (f^[i] χ) ν := by
    intro χ
    simp only [μ, map_sum, latticePairing_iterate_comp_inv]
    rfl
  have hinv : ∀ χ ∈ S, latticePairing T (f χ) μ = latticePairing T χ μ := by
    intro χ hχ
    rw [hμ, hμ]
    have e1 := Finset.sum_range_succ' (fun i => latticePairing T (f^[i] χ) ν) N
    have e2 := Finset.sum_range_succ (fun i => latticePairing T (f^[i] χ) ν) N
    have e3 : ∀ i, f^[i] (f χ) = f^[i + 1] χ := fun i => (Function.iterate_succ_apply f i χ).symm
    simp only [e3]
    rw [hper χ hχ] at e2
    simp only [Function.iterate_zero, id_eq] at e1
    linarith
  refine ⟨μ, ?_, ?_⟩
  · intro n X hX
    rw [weightSpace_cocharacter_eq_iSup hT j μ n] at hX ⊢
    have hle : (⨆ χ : characterLattice T, ⨆ (_ : latticePairing T χ μ = n), weightSpace j χ) ≤
        (⨆ χ : characterLattice T, ⨆ (_ : latticePairing T χ μ = n), weightSpace j χ).comap D := by
      refine iSup₂_le fun χ hχ => ?_
      intro Y hY
      rw [Submodule.mem_comap]
      by_cases hb : weightSpace j χ = ⊥
      · rw [hb, Submodule.mem_bot] at hY
        rw [hY, map_zero]
        exact Submodule.zero_mem _
      · have hfχ : latticePairing T (f χ) μ = n := (hinv χ hb).trans hχ
        exact (le_iSup₂ (f := fun χ (_ : latticePairing T χ μ = n) => weightSpace j χ) (f χ) hfχ)
          (targetMapLinear_mem_weightSpace_inv_comp j σ β hβ hY)
    exact hle hX
  · intro 𝔟 h𝔟 hν
    have hrefl : ∀ (i : ℕ) (X : Additive (lieKernel G k)), (⇑D)^[i] X ∈ 𝔟 → X ∈ 𝔟 := by
      intro i
      induction i with
      | zero => intro X hX; exact hX
      | succ i ih =>
        intro X hX
        rw [Function.iterate_succ_apply] at hX
        exact mem_of_injective_of_apply_mem D hDinj 𝔟 h𝔟 (ih _ hX)
    rw [weightSpace_cocharacter_eq_iSup hT j μ 0]
    refine iSup₂_le fun χ hχ => ?_
    intro X hX
    obtain ⟨i, hi, hpos⟩ : ∃ i ∈ Finset.range N, 0 ≤ latticePairing T (f^[i] χ) ν := by
      by_contra hcon
      have hcon' : ∀ i ∈ Finset.range N, latticePairing T (f^[i] χ) ν < 0 :=
        fun i hi => lt_of_not_ge fun h => hcon ⟨i, hi, h⟩
      have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hN.ne') hcon'
      rw [Finset.sum_const_zero, ← hμ, hχ] at hlt
      exact lt_irrefl _ hlt
    apply hrefl i
    apply hν (latticePairing T (f^[i] χ) ν).toNat
    rw [Int.toNat_of_nonneg hpos]
    exact weightSpace_le_weightSpace_cocharacter ν j (f^[i] χ) (hfD i hX)

end Langlands.GroupScheme
