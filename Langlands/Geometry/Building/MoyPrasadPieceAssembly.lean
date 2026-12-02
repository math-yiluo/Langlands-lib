import Langlands.Geometry.Building.MoyPrasadQuotientAssembly

/-!
# Assembling a quotient isomorphism from compatible pieces

Let `Gs, Gr` be subgroups of a group `Γ` with `⁅Gr, Gr⁆ ≤ Gs`, and `As, Ar` additive subgroups
of an abelian group `M`. The subgroups need not be nested. Suppose that `Gr` is the ordered
product of subgroups `Pr j ≤ Gr`, `j : Fin n`, that an ordered product of elements of the
`Pr j` lies in `Gs` exactly when each factor lies in the corresponding subgroup `Ps j`, and that
`Ar`, `As` are the sums of additive subgroups `Lr j`, `Ls j` contained in a family `W j` whose
sums vanish only termwise. The theorem `exists_assembled_hom` builds, from surjective
homomorphisms `Pr j → Lr j / (Lr j ∩ Ls j)` with kernels `Pr j ∩ Ps j`, a surjective
homomorphism `Gr → Ar / (Ar ∩ As)` with kernel `Gr ∩ Gs`. If the pieces are compatible with
endomorphisms `ρ i` of `Γ` and additive endomorphisms `ℓ i` of `M`, up to a change of the
index `j`, then so is the assembled homomorphism.
-/

noncomputable section

namespace Langlands.Geometry.Building.MoyPrasadPieceAssembly

/-- Every element of a supremum of submodules `N o` is a sum of elements `w j ∈ N (e j)`, for
a surjective enumeration `e : Fin n → ι` of the indices. -/
theorem exists_sum_of_mem_iSup {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (N : ι → Submodule R M) (e : Fin n → ι) (he : Function.Surjective e) {X : M}
    (hX : X ∈ ⨆ o, N o) : ∃ w : Fin n → M, (∀ j, w j ∈ N (e j)) ∧ ∑ j, w j = X := by
  classical
  refine Submodule.iSup_induction N
    (motive := fun X => ∃ w : Fin n → M, (∀ j, w j ∈ N (e j)) ∧ ∑ j, w j = X) hX ?_ ?_ ?_
  · intro o Y hY
    obtain ⟨j, rfl⟩ := he o
    refine ⟨Pi.single j Y, fun j' => ?_, ?_⟩
    · by_cases h : j' = j
      · subst h
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]
        exact zero_mem _
    · simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true]
  · exact ⟨0, fun _ => zero_mem _, by simp only [Pi.zero_apply, Finset.sum_const_zero]⟩
  · rintro _ _ ⟨w₁, h₁, rfl⟩ ⟨w₂, h₂, rfl⟩
    exact ⟨w₁ + w₂, fun j => add_mem (h₁ j) (h₂ j), by
      simp only [Pi.add_apply, Finset.sum_add_distrib]⟩

/-- Every element of `Multiplicative (A ⧸ S)` is the class of an element of `A`. -/
theorem exists_ofAdd_mk_eq {A : Type*} [AddGroup A] (S : AddSubgroup A)
    (m : Multiplicative (A ⧸ S)) :
    ∃ X : A, m = Multiplicative.ofAdd (QuotientAddGroup.mk X : A ⧸ S) := by
  obtain ⟨X, hX⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd m)
  exact ⟨X, by rw [hX, ofAdd_toAdd]⟩

variable {Γ M I : Type*} [Group Γ] [AddCommGroup M] {n : ℕ}

/-- Suppose every element of `As` is a sum of elements of subgroups `Ls j ≤ W j`, where sums of
elements of the `W j` vanish only termwise. If a sum of elements `X j ∈ W j` lies in `As`, then
every `X j` lies in `Ls j`. -/
theorem mem_piece_of_sum_mem {As : AddSubgroup M} {Ls W : Fin n → AddSubgroup M}
    (hAs : ∀ X ∈ As, ∃ w : Fin n → M, (∀ j, w j ∈ Ls j) ∧ ∑ j, w j = X)
    (hLsW : ∀ j, Ls j ≤ W j)
    (hW : ∀ w : Fin n → M, (∀ j, w j ∈ W j) → ∑ j, w j = 0 → ∀ j, w j = 0)
    (X : Fin n → M) (hX : ∀ j, X j ∈ W j) (hsum : ∑ j, X j ∈ As) (j : Fin n) :
    X j ∈ Ls j := by
  obtain ⟨w, hw, hws⟩ := hAs _ hsum
  have h0 : X j - w j = 0 :=
    hW (fun j => X j - w j) (fun j => sub_mem (hX j) (hLsW j (hw j)))
      (by rw [Finset.sum_sub_distrib, hws, sub_self]) j
  rw [sub_eq_zero.1 h0]
  exact hw j

/-- The assembly for a homomorphism `π : Gr →* Q` into a commutative group with kernel
`Gs.subgroupOf Gr`, that is, `Gr ∩ Gs`. -/
theorem exists_assembled_hom_of_commQuotient {Q : Type*} [CommGroup Q]
    {Gr Gs : Subgroup Γ} {Ar As : AddSubgroup M}
    {Pr Ps : Fin n → Subgroup Γ} {Lr Ls W : Fin n → AddSubgroup M}
    (π : Gr →* Q) (hπ : ∀ g : Gr, π g = 1 ↔ (g : Γ) ∈ Gs)
    (hPr : ∀ j, Pr j ≤ Gr)
    (hfac : ∀ g ∈ Gr, ∃ p : Fin n → Γ, (∀ j, p j ∈ Pr j) ∧ (List.ofFn p).prod = g)
    (huniq : ∀ p : Fin n → Γ, (∀ j, p j ∈ Pr j) →
      ((List.ofFn p).prod ∈ Gs ↔ ∀ j, p j ∈ Ps j))
    (hLr : ∀ j, Lr j ≤ Ar) (hLs : ∀ j, Ls j ≤ As)
    (hAr : ∀ X ∈ Ar, ∃ w : Fin n → M, (∀ j, w j ∈ Lr j) ∧ ∑ j, w j = X)
    (hAs : ∀ X ∈ As, ∃ w : Fin n → M, (∀ j, w j ∈ Ls j) ∧ ∑ j, w j = X)
    (hLrW : ∀ j, Lr j ≤ W j) (hLsW : ∀ j, Ls j ≤ W j)
    (hW : ∀ w : Fin n → M, (∀ j, w j ∈ W j) → ∑ j, w j = 0 → ∀ j, w j = 0)
    (φ : ∀ j, Pr j →* Multiplicative (Lr j ⧸ (Ls j).addSubgroupOf (Lr j)))
    (hφs : ∀ j, Function.Surjective (φ j))
    (hφk : ∀ j, (φ j).ker = (Ps j).subgroupOf (Pr j))
    (ρ : I → Γ →* Γ) (ℓ : I → M →+ M)
    (hcompat : ∀ (i : I) (j : Fin n) (g : Pr j) (X : Lr j),
      φ j g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
      ∃ (j' : Fin n) (hg : ρ i g ∈ Pr j') (hX : ℓ i X ∈ Lr j'),
        φ j' ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)) :
    ∃ Φ : Gr →* Multiplicative (Ar ⧸ As.addSubgroupOf Ar),
      Function.Surjective Φ ∧ Φ.ker = Gs.subgroupOf Gr ∧
      ∀ (i : I) (g : Gr) (X : Ar), Φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
        ∃ (hg : ρ i g ∈ Gr) (hX : ℓ i X ∈ Ar),
          Φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩) := by
  classical
  let inc : ∀ j, Pr j →* Gr := fun j => Subgroup.inclusion (hPr j)
  let ι : ∀ j, Lr j ⧸ (Ls j).addSubgroupOf (Lr j) →+ Ar ⧸ As.addSubgroupOf Ar := fun j =>
    addSubgroupQuotientMap (AddMonoidHom.id M) (fun _ hX => hLr j hX) (fun _ hX => hLs j hX)
  have hι : ∀ j (X : Lr j), ι j (QuotientAddGroup.mk X) =
      QuotientAddGroup.mk (⟨(X : M), hLr j X.2⟩ : Ar) := fun j X => rfl
  -- The ordered product, as a homomorphism to the commutative quotient.
  let Θ : (∀ j, Pr j) →* Q := MonoidHom.mk' (fun p => ∏ j, π (inc j (p j))) (by
    intro p q
    simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  -- The sum of the images of the pieces.
  let Λ : (∀ j, Pr j) →* Multiplicative (Ar ⧸ As.addSubgroupOf Ar) := MonoidHom.mk'
    (fun p => Multiplicative.ofAdd (∑ j, ι j (Multiplicative.toAdd (φ j (p j))))) (by
      intro p q
      simp only [Pi.mul_apply, map_mul, toAdd_mul, map_add, Finset.sum_add_distrib, ofAdd_add])
  have hΘ : ∀ p : ∀ j, Pr j, Θ p = ∏ j, π (inc j (p j)) := fun p => rfl
  have hΛ : ∀ p : ∀ j, Pr j,
      Λ p = Multiplicative.ofAdd (∑ j, ι j (Multiplicative.toAdd (φ j (p j)))) := fun p => rfl
  have hlistmem : ∀ p : Fin n → Γ, (∀ j, p j ∈ Gr) → (List.ofFn p).prod ∈ Gr := fun p hp =>
    Gr.list_prod_mem (List.forall_mem_ofFn_iff.2 hp)
  have hΘprod : ∀ (p : ∀ j, Pr j) (g : Gr),
      (List.ofFn fun j => (p j : Γ)).prod = g → Θ p = π g := by
    intro p g hg
    have h : g = (List.ofFn fun j => inc j (p j)).prod := by
      apply Subtype.ext
      rw [← hg, SubmonoidClass.coe_list_prod, List.map_ofFn]
      rfl
    rw [h, map_list_prod, List.map_ofFn, List.prod_ofFn]
    rfl
  have hΘker : ∀ p : ∀ j, Pr j, Θ p = 1 ↔ ∀ j, (p j : Γ) ∈ Ps j := by
    intro p
    rw [hΘprod p ⟨_, hlistmem _ fun j => hPr j (p j).2⟩ rfl, hπ]
    exact huniq _ fun j => (p j).2
  -- The value of `Λ` on representatives.
  have hΛrep : ∀ (p : ∀ j, Pr j) (X : ∀ j, Lr j),
      (∀ j, φ j (p j) = Multiplicative.ofAdd (QuotientAddGroup.mk (X j))) →
      Λ p = Multiplicative.ofAdd (QuotientAddGroup.mk
        (⟨∑ j, (X j : M), sum_mem fun j _ => hLr j (X j).2⟩ : Ar)) := by
    intro p X hpX
    rw [hΛ]
    congr 1
    simp only [hpX, toAdd_ofAdd, hι, ← QuotientAddGroup.mk_sum]
    congr 1
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum]
  have hΛker : ∀ p : ∀ j, Pr j, Λ p = 1 ↔ ∀ j, φ j (p j) = 1 := by
    intro p
    constructor
    · intro h j
      choose X hX using fun j => exists_ofAdd_mk_eq _ (φ j (p j))
      rw [hΛrep p X hX, ofAdd_eq_one, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf] at h
      have hj := mem_piece_of_sum_mem hAs hLsW hW (fun j => (X j : M))
        (fun j => hLrW j (X j).2) h j
      rw [hX j, ofAdd_eq_one, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact hj
    · intro h
      rw [hΛ]
      simp only [h, toAdd_one, map_zero, Finset.sum_const_zero, ofAdd_zero]
  have hφker : ∀ j (u : Pr j), φ j u = 1 ↔ (u : Γ) ∈ Ps j := fun j u => by
    rw [← MonoidHom.mem_ker, hφk j, Subgroup.mem_subgroupOf]
  have hker : ∀ p q : ∀ j, Pr j, Θ p = Θ q → Λ p = Λ q := by
    intro p q h
    have h1 : Θ (p * q⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    have h2 : Λ (p * q⁻¹) = 1 := by
      rw [hΛker]
      intro j
      rw [hφker]
      exact (hΘker _).1 h1 j
    rwa [map_mul, map_inv, mul_inv_eq_one] at h2
  have hfac' : ∀ g : Gr, ∃ p : ∀ j, Pr j, Θ p = π g := by
    intro g
    obtain ⟨p, hp, hprod⟩ := hfac g g.2
    exact ⟨fun j => ⟨p j, hp j⟩, hΘprod _ g hprod⟩
  choose sec hsec using hfac'
  let Φ : Gr →* Multiplicative (Ar ⧸ As.addSubgroupOf Ar) :=
    MonoidHom.mk' (fun g => Λ (sec g)) (by
      intro g h
      rw [← map_mul]
      apply hker
      rw [map_mul, hsec, hsec, hsec, map_mul])
  have hΦ : ∀ (g : Gr) (p : ∀ j, Pr j), Θ p = π g → Φ g = Λ p := fun g p h =>
    hker _ _ ((hsec g).trans h.symm)
  have hsurj : Function.Surjective Φ := by
    intro m
    obtain ⟨⟨X, hX⟩, rfl⟩ := exists_ofAdd_mk_eq _ m
    obtain ⟨w, hw, rfl⟩ := hAr X hX
    choose p hp using fun j =>
      hφs j (Multiplicative.ofAdd (QuotientAddGroup.mk (⟨w j, hw j⟩ : Lr j)))
    refine ⟨⟨_, hlistmem (fun j => (p j : Γ)) fun j => hPr j (p j).2⟩, ?_⟩
    rw [hΦ _ p (hΘprod p _ rfl), hΛrep p (fun j => ⟨w j, hw j⟩) hp]
  have hΦker : Φ.ker = Gs.subgroupOf Gr := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← hπ, ← hsec g, hΘker]
    change Λ (sec g) = 1 ↔ _
    rw [hΛker]
    exact forall_congr' fun j => hφker j _
  have hsingle : ∀ j (u : Pr j),
      Φ (inc j u) = Multiplicative.ofAdd (ι j (Multiplicative.toAdd (φ j u))) := by
    intro j u
    rw [hΦ (inc j u) (Pi.mulSingle j u)]
    · rw [hΛ]
      congr 1
      rw [Finset.sum_eq_single j]
      · rw [Pi.mulSingle_eq_same]
      · intro j' _ hne
        rw [Pi.mulSingle_eq_of_ne hne, map_one, toAdd_one, map_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    · rw [hΘ, Finset.prod_eq_single j]
      · rw [Pi.mulSingle_eq_same]
      · intro j' _ hne
        rw [Pi.mulSingle_eq_of_ne hne, map_one, map_one]
      · intro h
        exact absurd (Finset.mem_univ j) h
  refine ⟨Φ, hsurj, hΦker, ?_⟩
  intro i g X hgX
  obtain ⟨p, hp, hprod⟩ := hfac g g.2
  choose Y hY using fun j => exists_ofAdd_mk_eq _ (φ j ⟨p j, hp j⟩)
  choose j' hg' hX' hφ' using fun j => hcompat i j ⟨p j, hp j⟩ (Y j) (hY j)
  have hρmem : ρ i g ∈ Gr := by
    rw [← hprod, map_list_prod, List.map_ofFn]
    exact hlistmem _ fun j => hPr _ (hg' j)
  -- `ℓ i` preserves the pieces of `Ar`, hence `Ar`.
  have hℓL : ∀ j (Z : M), Z ∈ Lr j → ℓ i Z ∈ Ar := by
    intro j Z hZ
    obtain ⟨u, hu⟩ := hφs j (Multiplicative.ofAdd (QuotientAddGroup.mk (⟨Z, hZ⟩ : Lr j)))
    obtain ⟨j₁, -, hX₁, -⟩ := hcompat i j u ⟨Z, hZ⟩ hu
    exact hLr j₁ hX₁
  have hℓA : ∀ Z ∈ Ar, ℓ i Z ∈ Ar := by
    intro Z hZ
    obtain ⟨w, hw, rfl⟩ := hAr Z hZ
    rw [map_sum]
    exact sum_mem fun j _ => hℓL j _ (hw j)
  -- `ℓ i` maps the depth-`s` part of each piece into `As`: compatibility at `g = 1`.
  have hℓLs : ∀ j (Z : M), Z ∈ Lr j → Z ∈ Ls j → ℓ i Z ∈ As := by
    intro j Z hZr hZs
    have h1 : φ j 1 = Multiplicative.ofAdd (QuotientAddGroup.mk (⟨Z, hZr⟩ : Lr j)) := by
      rw [map_one]
      symm
      rw [ofAdd_eq_one, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact hZs
    obtain ⟨j₁, hg₁, hX₁, h₁⟩ := hcompat i j 1 ⟨Z, hZr⟩ h1
    have h2 : (⟨ρ i ((1 : Pr j) : Γ), hg₁⟩ : Pr j₁) = 1 :=
      Subtype.ext (by
        change ρ i ((1 : Pr j) : Γ) = ((1 : Pr j₁) : Γ)
        rw [Subgroup.coe_one, Subgroup.coe_one, map_one])
    rw [h2, map_one] at h₁
    have h3 := h₁.symm
    rw [ofAdd_eq_one, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h3
    exact hLs j₁ h3
  have hℓAs : ∀ Z ∈ Ar, Z ∈ As → ℓ i Z ∈ As := by
    intro Z hZr hZs
    obtain ⟨w, hw, rfl⟩ := hAr Z hZr
    have hws := mem_piece_of_sum_mem hAs hLsW hW w (fun j => hLrW j (hw j)) hZs
    rw [map_sum]
    exact sum_mem fun j _ => hℓLs j _ (hw j) (hws j)
  refine ⟨hρmem, hℓA X X.2, ?_⟩
  have hYmem : ∑ j, (Y j : M) ∈ Ar := sum_mem fun j _ => hLr j (Y j).2
  have hΦg : Φ g = Multiplicative.ofAdd (QuotientAddGroup.mk (⟨∑ j, (Y j : M), hYmem⟩ : Ar)) := by
    rw [hΦ g (fun j => ⟨p j, hp j⟩) (hΘprod _ g hprod)]
    exact hΛrep _ Y hY
  have hdiff : (X : M) - ∑ j, (Y j : M) ∈ As := by
    have h := Multiplicative.ofAdd.injective (hgX.symm.trans hΦg)
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf] at h
    exact h
  have hΦρ : Φ ⟨ρ i g, hρmem⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk
      (⟨∑ j, ℓ i (Y j), sum_mem fun j _ => hLr _ (hX' j)⟩ : Ar)) := by
    have hlist : (⟨ρ i g, hρmem⟩ : Gr) =
        (List.ofFn fun j => inc (j' j) ⟨ρ i (p j), hg' j⟩).prod := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_list_prod, List.map_ofFn]
      change ρ i (g : Γ) = (List.ofFn fun j => ρ i (p j)).prod
      rw [← hprod, map_list_prod, List.map_ofFn]
      rfl
    have hval : ∀ j, Φ (inc (j' j) ⟨ρ i (p j), hg' j⟩) = Multiplicative.ofAdd
        (QuotientAddGroup.mk (⟨ℓ i (Y j), hLr _ (hX' j)⟩ : Ar)) := by
      intro j
      rw [hsingle, hφ' j]
      rfl
    rw [hlist, map_list_prod, List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp_apply, hval, ← ofAdd_sum, ← QuotientAddGroup.mk_sum]
    congr 2
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum]
  rw [hΦρ]
  congr 1
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf]
  change ∑ j, ℓ i (Y j) - ℓ i X ∈ As
  have h := hℓAs _ (sub_mem X.2 hYmem) hdiff
  rw [map_sub, map_sum] at h
  rw [← neg_sub]
  exact neg_mem h

/-- **Assembly of a quotient isomorphism from compatible pieces.** Let `⁅Gr, Gr⁆ ≤ Gs`. Assume
that every element of `Gr` is an ordered product of elements of subgroups `Pr j ≤ Gr`, that
such a product lies in `Gs` exactly when every factor lies in `Ps j`, that `Ar` and `As` are
the sums of the subgroups `Lr j`, respectively `Ls j`, and that these lie in a family `W j`
whose sums vanish only termwise. Let `φ j : Pr j → Lr j / (Lr j ∩ Ls j)` be surjective
homomorphisms with kernels `Pr j ∩ Ps j`. Assume they are compatible with `ρ i` and `ℓ i` up to
a change of the index `j`: whenever `φ j g` is the class of `X ∈ Lr j`, there is `j'` with
`ρ i g ∈ Pr j'`, `ℓ i X ∈ Lr j'` and `φ j' (ρ i g)` the class of `ℓ i X`. Then there is a
surjective homomorphism `Gr → Ar / (Ar ∩ As)` with kernel `Gr ∩ Gs` such that, whenever the
image of `g ∈ Gr` is the class of `X ∈ Ar`, also `ρ i g ∈ Gr`, `ℓ i X ∈ Ar`, and the image of
`ρ i g` is the class of `ℓ i X`. -/
theorem exists_assembled_hom
    {Gr Gs : Subgroup Γ} {Ar As : AddSubgroup M}
    {Pr Ps : Fin n → Subgroup Γ} {Lr Ls W : Fin n → AddSubgroup M}
    (hcomm : ⁅Gr, Gr⁆ ≤ Gs)
    (hPr : ∀ j, Pr j ≤ Gr)
    (hfac : ∀ g ∈ Gr, ∃ p : Fin n → Γ, (∀ j, p j ∈ Pr j) ∧ (List.ofFn p).prod = g)
    (huniq : ∀ p : Fin n → Γ, (∀ j, p j ∈ Pr j) →
      ((List.ofFn p).prod ∈ Gs ↔ ∀ j, p j ∈ Ps j))
    (hLr : ∀ j, Lr j ≤ Ar) (hLs : ∀ j, Ls j ≤ As)
    (hAr : ∀ X ∈ Ar, ∃ w : Fin n → M, (∀ j, w j ∈ Lr j) ∧ ∑ j, w j = X)
    (hAs : ∀ X ∈ As, ∃ w : Fin n → M, (∀ j, w j ∈ Ls j) ∧ ∑ j, w j = X)
    (hLrW : ∀ j, Lr j ≤ W j) (hLsW : ∀ j, Ls j ≤ W j)
    (hW : ∀ w : Fin n → M, (∀ j, w j ∈ W j) → ∑ j, w j = 0 → ∀ j, w j = 0)
    (φ : ∀ j, Pr j →* Multiplicative (Lr j ⧸ (Ls j).addSubgroupOf (Lr j)))
    (hφs : ∀ j, Function.Surjective (φ j))
    (hφk : ∀ j, (φ j).ker = (Ps j).subgroupOf (Pr j))
    (ρ : I → Γ →* Γ) (ℓ : I → M →+ M)
    (hcompat : ∀ (i : I) (j : Fin n) (g : Pr j) (X : Lr j),
      φ j g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
      ∃ (j' : Fin n) (hg : ρ i g ∈ Pr j') (hX : ℓ i X ∈ Lr j'),
        φ j' ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)) :
    ∃ Φ : Gr →* Multiplicative (Ar ⧸ As.addSubgroupOf Ar),
      Function.Surjective Φ ∧ Φ.ker = Gs.subgroupOf Gr ∧
      ∀ (i : I) (g : Gr) (X : Ar), Φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
        ∃ (hg : ρ i g ∈ Gr) (hX : ℓ i X ∈ Ar),
          Φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩) := by
  have := subgroupOf_normal_of_commutator_le hcomm
  let _ : CommGroup (Gr ⧸ Gs.subgroupOf Gr) := quotientCommGroupOfCommutatorLE hcomm
  refine exists_assembled_hom_of_commQuotient (QuotientGroup.mk' (Gs.subgroupOf Gr)) ?_
    hPr hfac huniq hLr hLs hAr hAs hLrW hLsW hW φ hφs hφk ρ ℓ hcompat
  intro g
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]

end Langlands.Geometry.Building.MoyPrasadPieceAssembly
