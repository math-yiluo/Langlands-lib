import Langlands.Representation.RealReductive.Representation
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Tensor realizations of Hilbert representations of finite products

Mathlib has no completed tensor product of Hilbert spaces. A representation `π` of a finite
product `∏ i, G i` is nevertheless described as the completed tensor product of
representations `τ i` of the factors by a continuous multilinear map
`Φ : ∏ i, (τ i).Space → π.Space` which is equivariant, multiplies inner products and has
dense span (`TensorRealization`). For a single nonzero vector in all but one slot, the
remaining slot is a scaled isometric intertwiner of that factor into `π` restricted to the
factor (`TensorRealization.slice`). If `π` is irreducible then so is every factor
(`TensorRealization.isIrreducible_factor`); if every factor is unitary then so is `π`
(`TensorRealization.isUnitary`). -/

noncomputable section

namespace Langlands.RealReductive.HilbertRepresentation

open scoped InnerProductSpace

universe u v w x

variable {ι : Type x} [Fintype ι] {G : ι → Type u} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)]

/-- A realization of `π` as the completed tensor product of the representations `τ i` of
the factors: a continuous multilinear map that intertwines the coordinatewise actions,
multiplies inner products and has dense span. -/
structure TensorRealization (π : HilbertRepresentation.{max u x, w} (∀ i, G i))
    (τ : ∀ i, HilbertRepresentation.{u, v} (G i)) where
  /-- The map on pure tensors. -/
  map : ContinuousMultilinearMap ℂ (fun i => (τ i).Space) π.Space
  map_action : ∀ (g : ∀ i, G i) (y : ∀ i, (τ i).Space),
    π.action g (map y) = map fun i => (τ i).action (g i) (y i)
  inner_map : ∀ y z : ∀ i, (τ i).Space, ⟪map y, map z⟫_ℂ = ∏ i, ⟪y i, z i⟫_ℂ
  dense_span : Dense (Submodule.span ℂ (Set.range map) : Set π.Space)

/-- `π` is the completed tensor product of the `τ i`. -/
def IsTensorProduct (π : HilbertRepresentation.{max u x, w} (∀ i, G i))
    (τ : ∀ i, HilbertRepresentation.{u, v} (G i)) : Prop :=
  Nonempty (TensorRealization π τ)

namespace TensorRealization

variable {π : HilbertRepresentation.{max u x, w} (∀ i, G i)}
  {τ : ∀ i, HilbertRepresentation.{u, v} (G i)} (R : TensorRealization π τ)

/-- A closed subspace containing all pure tensors is everything. -/
theorem eq_top_of_map_mem (S : Submodule ℂ π.Space) (hS : IsClosed (S : Set π.Space))
    (h : ∀ y, R.map y ∈ S) : S = ⊤ := by
  have hle : Submodule.span ℂ (Set.range R.map) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨y, rfl⟩; exact h y)
  refine eq_top_iff.mpr fun v _ => ?_
  have hv : v ∈ closure (Submodule.span ℂ (Set.range R.map) : Set π.Space) :=
    R.dense_span.closure_eq.symm ▸ Set.mem_univ v
  exact (closure_minimal hle hS) hv

/-- Two continuous linear maps out of `π.Space` that agree on pure tensors are equal. -/
theorem ext_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {A B : π.Space →L[ℂ] F}
    (h : ∀ y, A (R.map y) = B (R.map y)) : A = B := by
  set f : π.Space →ₗ[ℂ] F := ((A - B : π.Space →L[ℂ] F) : π.Space →ₗ[ℂ] F) with hf
  have htop := R.eq_top_of_map_mem (LinearMap.ker f) (A - B).isClosed_ker
    fun y => by simp [f, h y]
  ext v
  have hv : v ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
  simpa [f, sub_eq_zero] using hv

include R in
/-- If `g i` acts on each factor by the scalar `c i`, then `g` acts on `π` by the product of
the scalars. -/
theorem action_eq_smul (g : ∀ i, G i) (c : ι → ℂ)
    (hc : ∀ i (z : (τ i).Space), (τ i).action (g i) z = c i • z) :
    π.action g = (∏ i, c i) • ContinuousLinearMap.id ℂ π.Space := by
  refine R.ext_map fun y => ?_
  rw [R.map_action]
  simp only [hc, R.map.map_smul_univ, smul_apply,
    ContinuousLinearMap.id_apply]

theorem norm_map_sq (y : ∀ i, (τ i).Space) :
    (‖R.map y‖ ^ 2 : ℂ) = ∏ i, (‖y i‖ ^ 2 : ℂ) := by
  have h := R.inner_map y y
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem map_ne_zero {y : ∀ i, (τ i).Space} (hy : ∀ i, y i ≠ 0) : R.map y ≠ 0 := by
  intro h0
  have h := R.norm_map_sq y
  rw [h0, norm_zero] at h
  have : ∏ i, (‖y i‖ ^ 2 : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by
      have := norm_ne_zero_iff.mpr (hy i)
      exact_mod_cast pow_ne_zero 2 this
  exact this (by simpa using h.symm)

include R in
/-- If `π` is nonzero then every factor is nonzero. -/
theorem nontrivial_factor [Nontrivial π.Space] (i : ι) : Nontrivial (τ i).Space := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have h0 : ∀ y, R.map y = 0 := fun y => R.map.map_coord_zero i (Subsingleton.elim _ _)
  have htop := R.eq_top_of_map_mem ⊥ isClosed_singleton h0
  obtain ⟨v, hv⟩ := exists_ne (0 : π.Space)
  exact hv (by simpa using (htop.symm ▸ Submodule.mem_top : v ∈ (⊥ : Submodule ℂ π.Space)))

variable [DecidableEq ι]

/-- The map on the slot `i` with the other slots fixed by `y`. -/
def slice (y : ∀ j, (τ j).Space) (i : ι) : (τ i).Space →L[ℂ] π.Space :=
  R.map.toContinuousLinearMap y i

@[simp] theorem slice_apply (y : ∀ j, (τ j).Space) (i : ι) (z : (τ i).Space) :
    R.slice y i z = R.map (Function.update y i z) := rfl

/-- A slice intertwines the factor `τ i` with `π` restricted along `Pi.mulSingle i`. -/
theorem slice_action (y : ∀ j, (τ j).Space) (i : ι) (h : G i) (z : (τ i).Space) :
    π.action (Pi.mulSingle i h) (R.slice y i z) = R.slice y i ((τ i).action h z) := by
  rw [slice_apply, slice_apply, R.map_action]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Inner products of a slice: the inner product of the slot times the squared norms of the
fixed vectors. -/
theorem inner_slice (y : ∀ j, (τ j).Space) (i : ι) (z z' : (τ i).Space) :
    ⟪R.slice y i z, R.slice y i z'⟫_ℂ =
      (∏ j ∈ Finset.univ.erase i, ⟪y j, y j⟫_ℂ) * ⟪z, z'⟫_ℂ := by
  rw [slice_apply, slice_apply, R.inner_map,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
    Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The slices at a fixed slot span the same subspace as all pure tensors. -/
theorem span_slices (i : ι) :
    Submodule.span ℂ (⋃ y : ∀ j, (τ j).Space, Set.range (R.slice y i)) =
      Submodule.span ℂ (Set.range R.map) := by
  apply le_antisymm
  · refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨y, rfl⟩, ⟨z, rfl⟩⟩
    exact ⟨_, rfl⟩
  · refine Submodule.span_mono ?_
    rintro _ ⟨y, rfl⟩
    exact Set.mem_iUnion.mpr ⟨y, y i, by simp⟩

/-- A slice whose fixed vectors are nonzero is injective. -/
theorem slice_injective {y : ∀ j, (τ j).Space} (hy : ∀ j, y j ≠ 0) (i : ι) :
    Function.Injective (R.slice y i) := by
  intro u v huv
  have hu : R.slice y i (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have h := R.inner_slice y i (u - v) (u - v)
  rw [hu, inner_zero_left] at h
  have hP : (∏ j ∈ Finset.univ.erase i, ⟪y j, y j⟫_ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => inner_self_ne_zero.mpr (hy j)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hP))

include R in
/-- If an element of the factor `G i` acts on `π` by a scalar, then it acts on `τ i` by the
same scalar. -/
theorem factor_action_eq_smul [Nontrivial π.Space] (i : ι) (h : G i) (c : ℂ)
    (hπ : ∀ v, π.action (Pi.mulSingle i h) v = c • v) (z : (τ i).Space) :
    (τ i).action h z = c • z := by
  have hfac (j : ι) : ∃ w : (τ j).Space, w ≠ 0 := by
    have := R.nontrivial_factor j
    exact exists_ne 0
  choose y hy using hfac
  refine R.slice_injective hy i ?_
  rw [← R.slice_action, hπ, map_smul]

omit [DecidableEq ι] in
/-- A continuous linear map preserving a subspace preserves its closure. -/
private theorem closure_mapsTo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (S : Submodule ℂ E) (hT : ∀ v ∈ S, T v ∈ S) :
    ∀ v ∈ S.topologicalClosure, T v ∈ S.topologicalClosure := by
  intro v hv
  have : v ∈ closure (S : Set E) := hv
  exact map_mem_closure T.continuous this fun w hw => hT w hw

include R in
/-- If `π` is irreducible then so is every factor. -/
theorem isIrreducible_factor (hπ : π.IsIrreducible) (i : ι) : (τ i).IsIrreducible := by
  have hn : Nontrivial π.Space := hπ.1
  have hfac (j : ι) : ∃ z : (τ j).Space, z ≠ 0 := by
    have := R.nontrivial_factor j
    exact exists_ne 0
  choose y hy using hfac
  refine ⟨R.nontrivial_factor i, fun W hW hinv => ?_⟩
  -- the closed span of the pure tensors with slot `i` in `W`
  let S : Submodule ℂ π.Space :=
    Submodule.span ℂ {v | ∃ z : ∀ j, (τ j).Space, z i ∈ W ∧ R.map z = v}
  have hSinv : ∀ g : ∀ j, G j, ∀ v ∈ S, π.action g v ∈ S := by
    intro g v hv
    refine Submodule.span_induction (p := fun v _ => π.action g v ∈ S) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨z, hz, rfl⟩
      exact Submodule.subset_span ⟨_, hinv (g i) _ hz, (R.map_action g z).symm⟩
    · simp
    · intro a b _ _ ha hb; simpa using S.add_mem ha hb
    · intro c a _ ha; simpa using S.smul_mem c ha
  have hU := hπ.2 S.topologicalClosure S.isClosed_topologicalClosure
    fun g => closure_mapsTo (π.action g) S (hSinv g)
  by_cases hW0 : W = ⊥
  · exact Or.inl hW0
  right
  obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hW0
  -- `S` contains a nonzero vector, so its closure is everything
  have hUtop : S.topologicalClosure = ⊤ := by
    refine hU.resolve_left fun hbot => ?_
    have hmem : R.map (Function.update y i w) ∈ S.topologicalClosure :=
      S.le_topologicalClosure (Submodule.subset_span ⟨Function.update y i w, by simpa using hwW, rfl⟩)
    rw [hbot] at hmem
    refine R.map_ne_zero (y := Function.update y i w) (fun j => ?_) ((Submodule.mem_bot ℂ).mp hmem)
    by_cases hj : j = i
    · subst hj; simpa using hw0
    · simpa [hj] using hy j
  by_contra hWtop
  have hc : CompleteSpace W := hW.completeSpace_coe
  have hperp : Wᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨w', hw'W, hw'0⟩ := (Submodule.ne_bot_iff Wᗮ).mp hperp
  set v := R.map (Function.update y i w') with hv
  have hv0 : v ≠ 0 := by
    refine R.map_ne_zero (fun j => ?_)
    by_cases hj : j = i
    · subst hj; simpa using hw'0
    · simpa [hj] using hy j
  -- `v` is orthogonal to `S`, hence to its closure, which is everything
  have hSv : S ≤ (ℂ ∙ v)ᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, hv, R.inner_map]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [Function.update_self]
    exact Submodule.inner_left_of_mem_orthogonal hz hw'W
  have hclo : S.topologicalClosure ≤ (ℂ ∙ v)ᗮ :=
    S.topologicalClosure_minimal hSv (Submodule.isClosed_orthogonal _)
  have hvv : v ∈ (ℂ ∙ v)ᗮ := hclo (hUtop.symm ▸ Submodule.mem_top)
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at hvv
  exact hv0 hvv

omit [DecidableEq ι] in
include R in
/-- If every factor is unitary then so is `π`. -/
theorem isUnitary (hτ : ∀ i, (τ i).IsUnitary) : π.IsUnitary := by
  intro g
  -- the subspace of vectors `a` with `⟪π g a, π g b⟫ = ⟪a, b⟫` for a fixed `b`
  let T (b : π.Space) : Submodule ℂ π.Space :=
    { carrier := {a | ⟪π.action g a, π.action g b⟫_ℂ = ⟪a, b⟫_ℂ}
      add_mem' := by
        intro a a' ha ha'
        simp only [Set.mem_ofPred_eq, map_add, inner_add_left] at ha ha' ⊢
        rw [ha, ha']
      zero_mem' := by simp
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_ofPred_eq, map_smul, inner_smul_left] at ha ⊢
        rw [ha] }
  have hT (b : π.Space) : IsClosed (T b : Set π.Space) :=
    isClosed_eq (by fun_prop) (by fun_prop)
  -- first for pure tensors `b`
  have hpure (z : ∀ i, (τ i).Space) : T (R.map z) = ⊤ := by
    refine R.eq_top_of_map_mem _ (hT _) fun y => ?_
    show ⟪π.action g (R.map y), π.action g (R.map z)⟫_ℂ = ⟪R.map y, R.map z⟫_ℂ
    rw [R.map_action, R.map_action, R.inner_map, R.inner_map]
    exact Finset.prod_congr rfl fun i _ => hτ i (g i) (y i) (z i)
  -- then for all `b`, by conjugate symmetry
  intro a b
  let T' : Submodule ℂ π.Space :=
    { carrier := {b | ⟪π.action g a, π.action g b⟫_ℂ = ⟪a, b⟫_ℂ}
      add_mem' := by
        intro b b' hb hb'
        simp only [Set.mem_ofPred_eq, map_add, inner_add_right] at hb hb' ⊢
        rw [hb, hb']
      zero_mem' := by simp
      smul_mem' := by
        intro c b hb
        simp only [Set.mem_ofPred_eq, map_smul, inner_smul_right] at hb ⊢
        rw [hb] }
  have hT' : IsClosed (T' : Set π.Space) := isClosed_eq (by fun_prop) (by fun_prop)
  have : T' = ⊤ := R.eq_top_of_map_mem _ hT' fun z => by
    have := hpure z
    exact (this.symm ▸ Submodule.mem_top : a ∈ T (R.map z))
  exact (this.symm ▸ Submodule.mem_top : b ∈ T')

end TensorRealization

end Langlands.RealReductive.HilbertRepresentation
