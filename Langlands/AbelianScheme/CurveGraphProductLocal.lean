import WeilConjectures.AlgebraicGeometry.Hilbert.Curve

/-! # Products of ideal sheaves of graphs of sections

Let `f : X ⟶ S` be separated and `T` an `S`-scheme. Every `T`-point `x : T ⟶ X` has a graph,
the closed immersion `⟨x, 𝟙⟩ : T ⟶ X ×_S T`, with ideal sheaf `I_x`. This module shows that if
`∏ᵢ I_{xᵢ} = ∏ⱼ I_{yⱼ}` for two families `x, y : Fin d → (T ⟶ X)`, then near every point `t` of
`T` at which the graphs of the `xᵢ` pass through pairwise different points (no graph point
`⟨xᵢ, 𝟙⟩(t)` lies on another graph `Γ_{x_{i'}}`), the family `y` is a permutation of `x`
(`Langlands.AbelianScheme.exists_perm_open_eq`). -/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- If `I * J` is contained in the kernel of `g : Y ⟶ Q` and the image of `g` does not meet the
support of `J`, then `I` is contained in the kernel of `g`: near every point of `Y`, some local
section of `J` is pulled back to a unit. -/
lemma le_ker_of_mul_le_ker {Y Q : Scheme.{u}} (g : Y ⟶ Q) {I J : Q.IdealSheafData}
    (h : I * J ≤ g.ker) (hJ : ∀ y, g y ∉ J.support) : I ≤ g.ker := by
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U a ha ↦ ?_
  rw [RingHom.mem_ker]
  refine TopCat.Presheaf.section_ext Y.sheaf _ _ _ fun y hy ↦ ?_
  have hgy : g y ∈ U.1 := hy
  obtain ⟨b, hb, hyb⟩ : ∃ b ∈ J.ideal U, g y ∈ Q.basicOpen b := by
    have := hJ y
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hgy, Scheme.mem_zeroLocus_iff] at this
    simp only [not_forall, not_not, exists_prop] at this
    exact this
  have hab : a * b ∈ RingHom.ker (g.app U).hom :=
    g.ideal_ker_le U (Scheme.IdealSheafData.le_def.mp h U (Ideal.mul_mem_mul ha hb))
  have hunit : IsUnit (Y.presheaf.germ (g ⁻¹ᵁ U) y hy (g.app U b)) := by
    rw [← Scheme.mem_basicOpen, ← Scheme.preimage_basicOpen]
    exact hyb
  have hzero : Y.presheaf.germ (g ⁻¹ᵁ U) y hy (g.app U a) *
      Y.presheaf.germ (g ⁻¹ᵁ U) y hy (g.app U b) = 0 := by
    rw [← map_mul, ← map_mul, RingHom.mem_ker.mp hab, map_zero]
  change _ = Y.presheaf.germ (g ⁻¹ᵁ U) y hy 0
  rw [map_zero]
  exact hunit.mul_left_eq_zero.mp hzero

/-- A point of the support of a finite product of ideal sheaves lies in the support of one of
the factors. -/
lemma exists_mem_support_of_mem_support_prod {Q : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (I : ι → Q.IdealSheafData) {q : Q} (hq : q ∈ (∏ i ∈ s, I i).support) :
    ∃ i ∈ s, q ∈ (I i).support := by
  revert hq
  refine Finset.prod_induction I (fun J ↦ q ∈ J.support → ∃ i ∈ s, q ∈ (I i).support)
    (fun J K hJ hK hq ↦ ?_) (fun hq ↦ ?_) (fun i hi hq ↦ ⟨i, hi, hq⟩)
  · rw [Scheme.IdealSheafData.support_mul] at hq
    rcases hq with hq | hq
    · exact hJ hq
    · exact hK hq
  · change q ∈ (⊤ : Q.IdealSheafData).support at hq
    rw [Scheme.IdealSheafData.support_top] at hq
    rw [← SetLike.mem_coe, TopologicalSpace.Closeds.coe_bot] at hq
    exact hq.elim

/-- A finite product of ideal sheaves is contained in each factor. -/
lemma prod_le_of_mem {Q : Scheme.{u}} {ι : Type*} (s : Finset ι) (I : ι → Q.IdealSheafData)
    {j : ι} (hj : j ∈ s) : ∏ i ∈ s, I i ≤ I j := by
  classical
  rw [← Finset.mul_prod_erase s I hj]
  exact fun _ ↦ Ideal.mul_le_left

section Graph

variable {X S : Scheme.{u}} (f : X ⟶ S) {T : Over S}

/-- The graph `⟨x, 𝟙⟩ : T ⟶ X ×_S T` of a `T`-point `x` of `X`. -/
noncomputable abbrev graphSection (x : T.left ⟶ X) (hx : x ≫ f = T.hom) :
    T.left ⟶ pullback f T.hom :=
  pullback.lift x (𝟙 T.left) (by simp [hx])

variable {f}

lemma support_ker_graphSection [IsSeparated f] (x : T.left ⟶ X) (hx : x ≫ f = T.hom) :
    SetLike.coe (graphSection f x hx).ker.support = Set.range (graphSection f x hx) := by
  have := isClosedImmersion_lift_id f x hx
  rw [Scheme.Hom.support_ker, (graphSection f x hx).isClosedEmbedding.isClosed_range.closure_eq]

lemma graphSection_eq_of_eq {x x' : T.left ⟶ X} (hx : x ≫ f = T.hom) (hx' : x' ≫ f = T.hom)
    {t t' : T.left} (h : graphSection f x hx t = graphSection f x' hx' t') : t = t' := by
  have := congrArg (pullback.snd f T.hom) h
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_snd, pullback.lift_snd] at this
  simpa using this

/-- The graph of a `T`-point pulled back along `g : T' ⟶ T` is the graph of the composite.
`⟨g ≫ x, 𝟙⟩` followed by the base change map `X ×_S T' ⟶ X ×_S T` equals `g ≫ ⟨x, 𝟙⟩`. -/
lemma graphSection_comp_map {T' : Over S} (g : T' ⟶ T) (x : T.left ⟶ X) (hx : x ≫ f = T.hom) :
    graphSection f (g.left ≫ x) (by rw [Category.assoc, hx, Over.w g]) ≫
      pullback.map f T'.hom f T.hom (𝟙 X) g.left (𝟙 S) (by simp) (by simp [Over.w g]) =
      g.left ≫ graphSection f x hx := by
  apply pullback.hom_ext <;> simp

/-- Pairwise distinctness of graph points is preserved by pulling back along `g : T' ⟶ T`. -/
lemma graphSection_ne_of_comp {T' : Over S} (g : T' ⟶ T) {d : ℕ} {x : Fin d → (T.left ⟶ X)}
    (hx : ∀ i, x i ≫ f = T.hom) {t' : T'.left}
    (ht : ∀ i i', i ≠ i' →
      graphSection f (x i) (hx i) (g.left t') ≠ graphSection f (x i') (hx i') (g.left t'))
    (i i' : Fin d) (hne : i ≠ i') :
    graphSection f (g.left ≫ x i) (by rw [Category.assoc, hx i, Over.w g]) t' ≠
      graphSection f (g.left ≫ x i') (by rw [Category.assoc, hx i', Over.w g]) t' := by
  intro h
  apply ht i i' hne
  have := congrArg (pullback.map f T'.hom f T.hom (𝟙 X) g.left (𝟙 S) (by simp)
    (by simp [Over.w g])) h
  rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, graphSection_comp_map,
    graphSection_comp_map, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at this

variable {d : ℕ} {x y : Fin d → (T.left ⟶ X)} (hx : ∀ i, x i ≫ f = T.hom)
  (hy : ∀ i, y i ≫ f = T.hom)

/-- If the products of the graph ideals of two families agree, every graph point of the second
family over `t` is a graph point of the first family over `t`. -/
lemma exists_graphSection_eq_of_prod_eq [IsSeparated f]
    (hJ : ∏ i, (graphSection f (x i) (hx i)).ker = ∏ i, (graphSection f (y i) (hy i)).ker)
    (j : Fin d) (t : T.left) :
    ∃ i, graphSection f (y j) (hy j) t = graphSection f (x i) (hx i) t := by
  have h₁ : graphSection f (y j) (hy j) t ∈ (∏ i, (graphSection f (y i) (hy i)).ker).support :=
    Scheme.IdealSheafData.support_antitone (prod_le_of_mem _ _ (Finset.mem_univ j))
      ((graphSection f (y j) (hy j)).range_subset_ker_support ⟨t, rfl⟩)
  rw [← hJ] at h₁
  obtain ⟨i, -, hi⟩ := exists_mem_support_of_mem_support_prod _ _ h₁
  rw [← SetLike.mem_coe, support_ker_graphSection] at hi
  obtain ⟨t', ht'⟩ := hi
  refine ⟨i, ?_⟩
  rw [← ht', graphSection_eq_of_eq _ _ ht']

/-- If the graph points of the `xᵢ` over `t` are pairwise different, the graph point of `xᵢ` over
`t` does not lie on the graph of `x_{i'}` for `i' ≠ i`. -/
lemma graphSection_notMem_range {t : T.left}
    (ht : ∀ i i', i ≠ i' → graphSection f (x i) (hx i) t ≠ graphSection f (x i') (hx i') t)
    {i i' : Fin d} (hne : i ≠ i') :
    graphSection f (x i) (hx i) t ∉ Set.range (graphSection f (x i') (hx i')) := by
  rintro ⟨t', h⟩
  obtain rfl := graphSection_eq_of_eq _ _ h
  exact ht _ _ hne h.symm

/-- If the products of the graph ideals of two families agree and the graph points of the first
family over `t` are pairwise different, then over `t` the graph points of the second family are
those of the first family, permuted. -/
lemma exists_perm_graphSection_eq [IsSeparated f]
    (hJ : ∏ i, (graphSection f (x i) (hx i)).ker = ∏ i, (graphSection f (y i) (hy i)).ker)
    (t : T.left)
    (ht : ∀ i i', i ≠ i' → graphSection f (x i) (hx i) t ≠ graphSection f (x i') (hx i') t) :
    ∃ σ : Equiv.Perm (Fin d), ∀ j,
      graphSection f (y j) (hy j) t = graphSection f (x (σ j)) (hx (σ j)) t := by
  choose φ hφ using fun j ↦ exists_graphSection_eq_of_prod_eq hx hy hJ j t
  choose ψ hψ using fun i ↦ exists_graphSection_eq_of_prod_eq hy hx hJ.symm i t
  have hφψ : ∀ i, φ (ψ i) = i := by
    intro i
    by_contra hne
    exact ht _ _ hne ((hφ (ψ i)).symm.trans (hψ i).symm)
  have hsurj : Function.Surjective φ := fun i ↦ ⟨ψ i, hφψ i⟩
  exact ⟨Equiv.ofBijective φ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, hφ⟩

/-- If the products of the graph ideals of two families agree, the graph points of the `xᵢ` over
`t` are pairwise different and the graph points of `y_j` and `x_i` over `t` coincide, then `y_j`
and `x_i` agree on an open neighbourhood of `t`. -/
lemma exists_open_eq_of_graphSection_eq [IsSeparated f]
    (hJ : ∏ i, (graphSection f (x i) (hx i)).ker = ∏ i, (graphSection f (y i) (hy i)).ker)
    (t : T.left)
    (ht : ∀ i i', i ≠ i' → graphSection f (x i) (hx i) t ≠ graphSection f (x i') (hx i') t)
    (i j : Fin d) (hij : graphSection f (y j) (hy j) t = graphSection f (x i) (hx i) t) :
    ∃ O : T.left.Opens, t ∈ O ∧ O.ι ≫ y j = O.ι ≫ x i := by
  classical
  set J := ∏ i' ∈ Finset.univ.erase i, (graphSection f (x i') (hx i')).ker with hJdef
  have hJsupp : ∀ q ∈ J.support, ∃ i' ≠ i, q ∈ Set.range (graphSection f (x i') (hx i')) := by
    intro q hq
    obtain ⟨i', hi', hq'⟩ := exists_mem_support_of_mem_support_prod _ _ hq
    rw [← SetLike.mem_coe, support_ker_graphSection] at hq'
    exact ⟨i', Finset.ne_of_mem_erase hi', hq'⟩
  let O : T.left.Opens := graphSection f (y j) (hy j) ⁻¹ᵁ
    ⟨(SetLike.coe J.support)ᶜ, J.support.isClosed.isOpen_compl⟩
  have htO : t ∈ O := by
    change graphSection f (y j) (hy j) t ∉ J.support
    rw [hij]
    intro hmem
    obtain ⟨i', hne, hi'⟩ := hJsupp _ hmem
    exact graphSection_notMem_range hx ht hne.symm hi'
  have := isClosedImmersion_lift_id f (x i) (hx i)
  have hle : (graphSection f (x i) (hx i)).ker ≤ (O.ι ≫ graphSection f (y j) (hy j)).ker := by
    refine le_ker_of_mul_le_ker _ (J := J) ?_ fun z hz ↦ z.2 hz
    rw [hJdef, Finset.mul_prod_erase Finset.univ (fun i' ↦ (graphSection f (x i') (hx i')).ker)
      (Finset.mem_univ i), hJ]
    exact (prod_le_of_mem _ _ (Finset.mem_univ j)).trans (Scheme.Hom.le_ker_comp _ _)
  have hfac := IsClosedImmersion.lift_fac _ _ hle
  have hlift : IsClosedImmersion.lift _ _ hle = O.ι := by
    have h₂ := congrArg (· ≫ pullback.snd f T.hom) hfac
    simp only [Category.assoc, pullback.lift_snd, Category.comp_id] at h₂
    exact h₂
  rw [hlift] at hfac
  refine ⟨O, htO, ?_⟩
  simpa using (congrArg (· ≫ pullback.fst f T.hom) hfac).symm

/-- **Local permutation lemma.** If the products of the graph ideals of two families `x`, `y` of
`T`-points agree and the graph points of the `xᵢ` over `t` are pairwise different, then on an open
neighbourhood of `t` the family `y` is a permutation of the family `x`. -/
lemma exists_perm_open_eq [IsSeparated f]
    (hJ : ∏ i, (graphSection f (x i) (hx i)).ker = ∏ i, (graphSection f (y i) (hy i)).ker)
    (t : T.left)
    (ht : ∀ i i', i ≠ i' → graphSection f (x i) (hx i) t ≠ graphSection f (x i') (hx i') t) :
    ∃ σ : Equiv.Perm (Fin d), ∃ W : T.left.Opens, t ∈ W ∧ ∀ j, W.ι ≫ y j = W.ι ≫ x (σ j) := by
  obtain ⟨σ, hσ⟩ := exists_perm_graphSection_eq hx hy hJ t ht
  choose O hO hOeq using fun j ↦ exists_open_eq_of_graphSection_eq hx hy hJ t ht (σ j) j (hσ j)
  let W : T.left.Opens := ⟨⋂ j, (O j : Set T.left), isOpen_iInter_of_finite fun j ↦ (O j).isOpen⟩
  refine ⟨σ, W, Set.mem_iInter.mpr hO, fun j ↦ ?_⟩
  have hle : W ≤ O j := Set.iInter_subset _ j
  rw [← Scheme.homOfLE_ι T.left hle, Category.assoc, hOeq j, ← Category.assoc]

end Graph

end Langlands.AbelianScheme
