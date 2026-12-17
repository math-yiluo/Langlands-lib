import Langlands.Covering.KazhdanPatterson.KPLeviBlockOccurrences
import Langlands.Covering.KazhdanPatterson.KPIsotypicComponentUniqueness

/-! # Extracting a local tensor intertwiner from global block spaces -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson
open private mixed_dual_action from Langlands.Covering.KazhdanPatterson.KPIsotypicComponentUniqueness

section Compression

variable {H M : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [Group M]
  {D U L : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup L] [Module ℂ L]
  {σ : Representation ℂ M D} {π : Representation ℂ M U} {Z : Submodule ℂ D}
  {θ : Representation ℂ H L} {j : H →* M}

/-- Pairing with an occurrence of an admissible representation and using
smooth duality on a subgroup gives a nonzero map into the restriction. -/
theorem DenseLocalImages.compress (hd : DenseLocalImages π σ Z)
    (hi : π.IsIrreducible) (ha : IsAdmissible (π.comp j)) (hs : IsSmooth θ)
    (hu : ∀ h x y, inner ℂ (σ (j h) x) (σ (j h) y) = inner ℂ x y)
    (s : θ.IntertwiningMap (σ.comp j)) (w : L) (hw : s w ∈ Z) (hn : s w ≠ 0) :
    ∃ F : θ.IntertwiningMap (π.comp j), F w ≠ 0 := by
  have h0 : innerSL ℂ (s w) (s w) ≠ 0 := fun h => hn (inner_self_eq_zero.mp h)
  obtain ⟨f,_,v,hv⟩ := hd.test (innerSL ℂ (s w)) hw h0
  let := hi
  have hf : Function.Injective f := by
    apply (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right
    intro he
    apply hv
    rw [he]
    exact map_zero _
  let g : Representation.IntertwiningMap (π.comp j) (σ.comp j) :=
    ⟨f.toLinearMap,fun h => LinearMap.ext (Representation.IntertwiningMap.isIntertwining π σ f (j h))⟩
  let b : InvariantPositiveForm (σ.comp j) := ⟨InnerProductSpace.toCore,hu⟩
  let a := b.comap g hf
  let e := a.smoothDualEquiv (Renard.CompactRepresentation.HermitianProof.compactOpenCofinal H) ha
  let T := kpMixedSmoothDual b g s hs
  let F : θ.IntertwiningMap (π.comp j) :=
    { toLinearMap := e.symm.toLinearMap.comp T
      isIntertwining' := by
        intro h
        apply LinearMap.ext
        intro x
        change e.symm (T (θ h x)) = (π.comp j) h (e.symm (T x))
        apply e.injective
        rw [e.apply_symm_apply]
        refine Eq.trans ?_ (a.toSmoothDual_apply_action ha.1 h (e.symm (T x))).symm
        change T (θ h x) = smoothContragredient (π.comp j) h (e (e.symm (T x)))
        rw [e.apply_symm_apply]
        exact Subtype.ext (mixed_dual_action b g s h x).symm }
  refine ⟨F, fun h => hv ?_⟩
  have he : T w = 0 := by
    change e.symm (T w) = 0 at h
    rw [← e.apply_symm_apply (T w),h,map_zero]
  exact congrArg (fun q : SmoothDual (π.comp j) => q.val v) he

end Compression

variable {I : Type} [Fintype I] {G E V : I → Type}
  [∀ i, Group (G i)] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {τ : ∀ i, Representation ℂ (G i) (V i)} {ρ : ∀ i, Representation ℂ (G i) (E i)}
  {W : ∀ i, Submodule ℂ (E i)} {D : Type} [NormedAddCommGroup D]

/-- A continuous multilinear map nonzero on the block spaces is nonzero
on a tuple of vectors in individual images of the indicated local models. -/
theorem exists_local_images_nonzero [NormedSpace ℂ D]
    (hd : ∀ i, DenseLocalImages (τ i) (ρ i) (W i)) (T : ContinuousMultilinearMap ℂ E D)
    (x : ∀ i, E i) (hx : ∀ i, x i ∈ W i) (hne : T x ≠ 0) :
    ∃ f : ∀ i, (τ i).IntertwiningMap (ρ i), (∀ i v, f i v ∈ W i) ∧
      ∃ v : ∀ i, V i, T (fun i => f i (v i)) ≠ 0 := by
  classical
  have step (s : Finset I) : ∃ y : ∀ i, E i, (∀ i, y i ∈ W i) ∧ T y ≠ 0 ∧
      ∀ i ∈ s, ∃ f : (τ i).IntertwiningMap (ρ i), (∀ v, f v ∈ W i) ∧ ∃ v, f v = y i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,hx,hne,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨y,hy,hne',hs⟩ := ih
      have hn : T.toContinuousLinearMap y i (y i) ≠ 0 := by
        change T (Function.update y i (y i)) ≠ 0
        rwa [Function.update_eq_self]
      obtain ⟨f,hf,v,hv⟩ := (hd i).test _ (hy i) hn
      refine ⟨Function.update y i (f v),?_,hv,?_⟩
      · intro j
        by_cases e : j = i
        · subst j
          rw [Function.update_self]
          exact hf v
        · rw [Function.update_of_ne e]
          exact hy j
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨f,hf,v,(Function.update_self _ _ _).symm⟩
        · rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
          exact hs j hj
  obtain ⟨y,_,hne',hy⟩ := step Finset.univ
  choose f hf hv using fun i => hy i (Finset.mem_univ i)
  choose v h using hv
  exact ⟨f,hf,v,by rwa [funext h]⟩

variable {M P : Type} [Group M] [Group P] [InnerProductSpace ℂ D]

/-- A continuous multilinear map nonzero on the specified global block
spaces, equivariant under a common group acting through the given maps. -/
def HasEquivariantBlockMap (ρ : ∀ i, Representation ℂ (G i) (E i)) (W : ∀ i, Submodule ℂ (E i))
    (σ : Representation ℂ M D) (Z : Submodule ℂ D) (α : P →* M) (β : P →* ∀ i, G i) : Prop :=
  ∃ T : ContinuousMultilinearMap ℂ E D,
    (∃ x, (∀ i, x i ∈ W i) ∧ T x ≠ 0) ∧
    ∀ x, (∀ i, x i ∈ W i) → T x ∈ Z ∧ ∀ p, T (fun i => ρ i (β p i) (x i)) = σ (α p) (T x)

variable {H U : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
  [AddCommGroup U] [Module ℂ U] {π : Representation ℂ M U}
  {σ : Representation ℂ M D} {Z : Submodule ℂ D} {α : P →* M} {β : P →* ∀ i, G i}

/-- Localize a global multilinear map on a common subgroup. The prescribed
tensor action must act componentwise on pure tensors along the surjection. -/
theorem HasEquivariantBlockMap.localize (h : HasEquivariantBlockMap ρ W σ Z α β)
    (hd : ∀ i, DenseLocalImages (τ i) (ρ i) (W i)) (hz : DenseLocalImages π σ Z)
    (j : H →* M) (p : P → H) (hp : Function.Surjective p) (hj : ∀ a, j (p a) = α a)
    (θ : Representation ℂ H (PiTensorProduct ℂ V)) (hs : IsSmooth θ)
    (ht : ∀ a v, θ (p a) (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => τ i (β a i) (v i)))
    (hi : π.IsIrreducible) (ha : IsAdmissible (π.comp j))
    (hu : ∀ h x y, inner ℂ (σ (j h) x) (σ (j h) y) = inner ℂ x y) :
    ∃ (F : θ.IntertwiningMap (π.comp j)) (w : PiTensorProduct ℂ V), F w ≠ 0 := by
  obtain ⟨T,⟨x,hx,hne⟩,hT⟩ := h
  obtain ⟨f,hf,v,hv⟩ := exists_local_images_nonzero hd T x hx hne
  let S := PiTensorProduct.lift (T.toMultilinearMap.compLinearMap (fun i => (f i).toLinearMap))
  have S_pure (w : ∀ i, V i) : S (PiTensorProduct.tprod ℂ w) = T (fun i => f i (w i)) := by
    simp [S]
  let s : θ.IntertwiningMap (σ.comp j) :=
    { toLinearMap := S
      isIntertwining' := by
        intro g
        obtain ⟨a,rfl⟩ := hp g
        apply LinearMap.ext
        intro u
        change S (θ (p a) u) = σ (j (p a)) (S u)
        induction u using PiTensorProduct.induction_on with
        | add u w h₁ h₂ => rw [map_add,map_add,map_add,map_add,h₁,h₂]
        | smul_tprod b w =>
          rw [map_smul,map_smul,map_smul,map_smul,ht,hj,S_pure,S_pure]
          simp only [Representation.IntertwiningMap.isIntertwining]
          rw [(hT _ (fun i => hf i (w i))).2] }
  have hw : s (PiTensorProduct.tprod ℂ v) ∈ Z := by
    change S _ ∈ Z
    rw [S_pure]
    exact (hT _ (fun i => hf i (v i))).1
  have hn : s (PiTensorProduct.tprod ℂ v) ≠ 0 := by
    change S _ ≠ 0
    rwa [S_pure]
  obtain ⟨F,hF⟩ := hz.compress hi ha hs hu s _ hw hn
  exact ⟨F,_,hF⟩

end Langlands.KazhdanPatterson
