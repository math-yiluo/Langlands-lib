import Langlands.Representation.Archimedean.CompactIsotypicProjection
import Langlands.Analysis.Meromorphic.PiOperatorAssembly

/-!
# The Hilbert multiplicity space of a matrix type of a subgroup

Let `π` be a representation of a group `G` on a complex inner product space `E`, `K` a
subgroup of `G` and `τ : K →* Matrix (Fin d) (Fin d) ℂ` a matrix representation of `K`.

* `multiplicitySpace π K τ` is the subspace of `PiLp 2 (fun _ : Fin d => E)` of the tuples
  `(x_i)` with `π(k) x_j = ∑_i τ(k)_{ij} x_i` for every `k ∈ K`. These are the families
  `x_i = T(e_i)` of the `K`-intertwiners `T : ℂ^d → E` from `τ` to `π`
  (`multiplicitySpaceEquiv`). It is closed (`isClosed_multiplicitySpace`), hence a Hilbert space
  when `E` is.
* `multiplicityAction π K τ j hcomm` is the action `a ↦ (x_i ↦ π(j a) x_i)` of a group `A`
  mapped to `G` by `j` with image commuting with `K`. It is unitary if `π` is
  (`inner_multiplicityAction`) and jointly continuous if `π` and `j` are
  (`isContinuousRepresentation_multiplicityAction`).
* `natCast_mul_inner_apply`: if `π` is unitary on `K` and `τ` is unitary and irreducible, then
  `d ⟪x_i, y_l⟫ = δ_{il} ⟪x, y⟫` for `x, y` in the multiplicity space. The matrix
  `(⟪x_i, y_l⟫)_{il}` commutes with every `τ(k)`, so it is scalar by Schur's lemma.
* `isTopologicallyIrreducible_multiplicityAction`: if moreover `E` is a Hilbert space, `π` is
  topologically irreducible, `G = j(A) K` and the multiplicity space is nonzero, then the
  multiplicity space is topologically irreducible under `A`.

For `G = A × K` this is the irreducibility half of the familiar statement that an irreducible
unitary representation of `A × K` containing the `K`-type `τ` is `τ ⊗ P` with `P` an irreducible
unitary representation of `A`, with `P` realized as the multiplicity space; the module does not
construct the isomorphism with `τ ⊗ P`. See `IsotypicMultiplicitySpace.md`.
-/

noncomputable section

open scoped InnerProductSpace Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Analysis.Meromorphic (piAssemble)

variable {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (π : G →* (E →L[ℂ] E)) (K : Subgroup G) {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)

/-! ## The multiplicity space -/

/-- **The multiplicity space of `τ` in `π`**: the tuples `(x_i)_{i < d}` of vectors of `E`
with `π(k) x_j = ∑_i τ(k)_{ij} x_i` for every `k ∈ K` and every `j`, inside the Hilbert sum
`PiLp 2 (fun _ : Fin d => E)`. -/
def multiplicitySpace : Submodule ℂ (PiLp 2 (fun _ : Fin d => E)) where
  carrier := {x | ∀ (k : K) (j : Fin d), π k (x j) = ∑ i, τ k i j • x i}
  zero_mem' := by
    intro k j
    simp
  add_mem' {x y} hx hy := by
    intro k j
    simp only [PiLp.add_apply, map_add, hx k j, hy k j, smul_add, Finset.sum_add_distrib]
  smul_mem' c x hx := by
    intro k j
    rw [PiLp.smul_apply, map_smul, hx k j, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [PiLp.smul_apply, smul_comm]

variable {π K τ} in
theorem mem_multiplicitySpace_iff (x : PiLp 2 (fun _ : Fin d => E)) :
    x ∈ multiplicitySpace π K τ ↔ ∀ (k : K) (j : Fin d), π k (x j) = ∑ i, τ k i j • x i :=
  Iff.rfl

theorem isClosed_multiplicitySpace :
    IsClosed (multiplicitySpace π K τ : Set (PiLp 2 (fun _ : Fin d => E))) := by
  have h : (multiplicitySpace π K τ : Set (PiLp 2 (fun _ : Fin d => E))) =
      ⋂ (k : K) (j : Fin d), {x | π k (x j) = ∑ i, τ k i j • x i} := by
    ext x
    simp only [SetLike.mem_coe, mem_multiplicitySpace_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  refine isClosed_iInter fun k => isClosed_iInter fun j => isClosed_eq ?_ ?_
  · exact (π k).continuous.comp (PiLp.continuous_apply 2 _ j)
  · exact continuous_finsetSum _ fun i _ => continuous_const.smul (PiLp.continuous_apply 2 _ i)

instance [CompleteSpace E] : CompleteSpace (multiplicitySpace π K τ) :=
  (isClosed_multiplicitySpace π K τ).completeSpace_coe

/-! ## The multiplicity space and the intertwiners -/

/-- The `K`-intertwiner `v ↦ ∑_i v_i x_i` from `τ` to `π` of a tuple of the multiplicity space. -/
def multiplicitySpaceEquiv :
    multiplicitySpace π K τ ≃ₗ[ℂ] intertwiners π K d τ where
  toFun x := ⟨Fintype.linearCombination ℂ fun i => (x : PiLp 2 (fun _ : Fin d => E)) i,
    fun k v => by
      have hx := x.2
      simp only [Fintype.linearCombination_apply, map_sum, map_smul]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(mem_multiplicitySpace_iff _).mp hx k j, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]⟩
  invFun T := ⟨WithLp.toLp 2 fun i => T.1 (Pi.single i 1), fun k j => by
    have h := T.2 k (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at h
    change π k (T.1 (Pi.single j 1)) = ∑ i, τ k i j • T.1 (Pi.single i 1)
    rw [← h]
    conv_lhs => rw [show (τ k).col j = ∑ i, τ k i j • (Pi.single i 1 : Fin d → ℂ) by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul]⟩
  map_add' x y := by
    apply Subtype.ext
    refine LinearMap.ext fun v => ?_
    simp only [Fintype.linearCombination_apply, Submodule.coe_add, PiLp.add_apply, smul_add,
      Finset.sum_add_distrib, LinearMap.add_apply]
  map_smul' c x := by
    apply Subtype.ext
    refine LinearMap.ext fun v => ?_
    simp only [Fintype.linearCombination_apply, Submodule.coe_smul, PiLp.smul_apply,
      LinearMap.smul_apply, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  left_inv x := by
    apply Subtype.ext
    refine PiLp.ext fun i => ?_
    simp
  right_inv T := by
    apply Subtype.ext
    apply LinearMap.pi_ext'
    intro i
    ext
    simp

theorem multiplicitySpaceEquiv_apply (x : multiplicitySpace π K τ) (v : Fin d → ℂ) :
    (multiplicitySpaceEquiv π K τ x : (Fin d → ℂ) →ₗ[ℂ] E) v = ∑ i, v i • (x : PiLp 2 _) i :=
  rfl

/-! ## The action of a commuting group -/

/-- The operator `(x_i) ↦ (T x_i)` of `PiLp 2 (fun _ : Fin d => E)`. -/
def diagonalOperator (T : E →L[ℂ] E) :
    PiLp 2 (fun _ : Fin d => E) →L[ℂ] PiLp 2 (fun _ : Fin d => E) :=
  piAssemble fun i => T.comp (PiLp.proj 2 (fun _ : Fin d => E) i)

@[simp]
theorem diagonalOperator_apply (T : E →L[ℂ] E) (x : PiLp 2 (fun _ : Fin d => E)) (i : Fin d) :
    diagonalOperator T x i = T (x i) :=
  rfl

variable {π K τ} in
theorem diagonalOperator_mem {T : E →L[ℂ] E} (hT : ∀ (k : K) (v : E), π k (T v) = T (π k v))
    {x : PiLp 2 (fun _ : Fin d => E)} (hx : x ∈ multiplicitySpace π K τ) :
    diagonalOperator T x ∈ multiplicitySpace π K τ := by
  intro k l
  simp only [diagonalOperator_apply]
  rw [hT k, hx k l, map_sum]
  simp only [map_smul]

variable {A : Type*} [Group A] (j : A →* G) (hcomm : ∀ (a : A) (k : K), j a * k = k * j a)

include hcomm in
theorem multiplicityAction_commute (a : A) (k : K) (v : E) : π k (π (j a) v) = π (j a) (π k v) := by
  have h := congrArg (fun g => π g v) (hcomm a k)
  simp only [map_mul, mul_apply_eq_comp] at h
  exact h.symm

/-- **The action on the multiplicity space** of a group `A` mapped to `G` by `j`, with image
commuting with `K`: `a` acts by `(x_i) ↦ (π(j a) x_i)`. -/
def multiplicityAction :
    A →* (multiplicitySpace π K τ →L[ℂ] multiplicitySpace π K τ) where
  toFun a := ((diagonalOperator (π (j a))).comp (multiplicitySpace π K τ).subtypeL).codRestrict _
    fun x => diagonalOperator_mem (multiplicityAction_commute π K j hcomm a) x.2
  map_one' := by
    refine ContinuousLinearMap.ext fun x => Subtype.ext (PiLp.ext fun i => ?_)
    simp
  map_mul' a b := by
    refine ContinuousLinearMap.ext fun x => Subtype.ext (PiLp.ext fun i => ?_)
    change π (j (a * b)) ((x : PiLp 2 (fun _ : Fin d => E)) i) =
      π (j a) (π (j b) ((x : PiLp 2 (fun _ : Fin d => E)) i))
    simp only [map_mul, mul_apply_eq_comp]

@[simp]
theorem multiplicityAction_apply (a : A) (x : multiplicitySpace π K τ) (i : Fin d) :
    (multiplicityAction π K τ j hcomm a x : PiLp 2 (fun _ : Fin d => E)) i =
      π (j a) ((x : PiLp 2 (fun _ : Fin d => E)) i) :=
  rfl

/-- The action on the multiplicity space is unitary if `π` is unitary on the image of `A`. -/
theorem inner_multiplicityAction (hu : ∀ (a : A) (v w : E), ⟪π (j a) v, π (j a) w⟫_ℂ = ⟪v, w⟫_ℂ)
    (a : A) (x y : multiplicitySpace π K τ) :
    ⟪multiplicityAction π K τ j hcomm a x, multiplicityAction π K τ j hcomm a y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [multiplicityAction_apply, multiplicityAction_apply, hu]

/-- The action on the multiplicity space is jointly continuous if `π` is and `j` is
continuous. -/
theorem isContinuousRepresentation_multiplicityAction [TopologicalSpace G] [TopologicalSpace A]
    (hπ : IsContinuousRepresentation π) (hj : Continuous j) :
    IsContinuousRepresentation (multiplicityAction π K τ j hcomm) := by
  unfold IsContinuousRepresentation at hπ ⊢
  refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_pi fun i => ?_))
  have h1 : Continuous fun p : A × multiplicitySpace π K τ =>
      ((p.2 : PiLp 2 (fun _ : Fin d => E)) i) :=
    (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_snd)
  exact hπ.comp ((hj.comp continuous_fst).prodMk h1)

/-! ## Schur's lemma on the coordinates -/

variable {π K τ} in
/-- **The coordinates of the multiplicity space are orthogonal.** If `π` is unitary on `K` and
`τ` is unitary and irreducible, then `d ⟪x_i, y_l⟫ = δ_{il} ⟪x, y⟫` for `x, y` in the
multiplicity space. -/
theorem natCast_mul_inner_apply (hu : ∀ (k : K) (v w : E), ⟪π k v, π k w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hτu : ∀ k, τ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hτi : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ v ∈ W, τ k *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {x y : PiLp 2 (fun _ : Fin d => E)} (hx : x ∈ multiplicitySpace π K τ)
    (hy : y ∈ multiplicitySpace π K τ) (i l : Fin d) :
    (d : ℂ) * ⟪x i, y l⟫_ℂ = if i = l then ⟪x, y⟫_ℂ else 0 := by
  let B : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i l => ⟪x i, y l⟫_ℂ
  have hB (k : K) : B = (τ k)ᴴ * B * τ k := by
    ext i l
    simp only [B, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [← hu k, hx k i, hy k l, sum_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_smul_left, inner_smul_right, RCLike.star_def]
    ring
  have hcommB (k : K) : τ k * B = B * τ k := by
    have hτ : τ k * (τ k)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hτu k)
    calc τ k * B = τ k * ((τ k)ᴴ * B * τ k) := by rw [← hB k]
      _ = (τ k * (τ k)ᴴ) * B * τ k := by simp only [Matrix.mul_assoc]
      _ = B * τ k := by rw [hτ, Matrix.one_mul]
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute τ hτi B hcommB
  have hBil : ⟪x i, y l⟫_ℂ = c * (1 : Matrix (Fin d) (Fin d) ℂ) i l := by
    have := congrFun (congrFun hc i) l
    simpa [B] using this
  have hxy : ⟪x, y⟫_ℂ = (d : ℂ) * c := by
    rw [PiLp.inner_apply]
    have h (m : Fin d) : ⟪x m, y m⟫_ℂ = c := by
      have := congrFun (congrFun hc m) m
      simpa [B] using this
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hBil, hxy, Matrix.one_apply]
  split_ifs <;> ring

/-! ## Irreducibility -/

/-- The closed subspace of `E` spanned by the coordinates of the tuples in `Y`. -/
def coordinateClosure (Y : Submodule ℂ (multiplicitySpace π K τ)) : Submodule ℂ E :=
  (Submodule.span ℂ {v | ∃ x ∈ Y, ∃ i, v = (x : PiLp 2 (fun _ : Fin d => E)) i}).topologicalClosure

variable {π K τ} in
theorem coord_mem_coordinateClosure {Y : Submodule ℂ (multiplicitySpace π K τ)}
    {x : multiplicitySpace π K τ} (hx : x ∈ Y) (i : Fin d) :
    (x : PiLp 2 (fun _ : Fin d => E)) i ∈ coordinateClosure π K τ Y :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, i, rfl⟩)

/-- A continuous operator preserving a subspace preserves its closure. -/
theorem map_mem_topologicalClosure {S : Submodule ℂ E} (T : E →L[ℂ] E) (hT : ∀ v ∈ S, T v ∈ S)
    {v : E} (hv : v ∈ S.topologicalClosure) : T v ∈ S.topologicalClosure := by
  have hle : S ≤ S.topologicalClosure.comap T.toLinearMap := fun w hw =>
    S.le_topologicalClosure (hT w hw)
  exact S.topologicalClosure_minimal hle (S.isClosed_topologicalClosure.preimage T.continuous) hv

variable {π K τ j hcomm} in
theorem coordinateClosure_invariant {Y : Submodule ℂ (multiplicitySpace π K τ)}
    (hY : ∀ (a : A), ∀ x ∈ Y, multiplicityAction π K τ j hcomm a x ∈ Y)
    (hgen : ∀ g : G, ∃ (a : A) (k : K), g = j a * k) (g : G) :
    ∀ v ∈ coordinateClosure π K τ Y, π g v ∈ coordinateClosure π K τ Y := by
  obtain ⟨a, k, rfl⟩ := hgen g
  let S := Submodule.span ℂ {v | ∃ x ∈ Y, ∃ i, v = (x : PiLp 2 (fun _ : Fin d => E)) i}
  have hk : ∀ v ∈ S, π k v ∈ S := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, hx, i, rfl⟩
      rw [(mem_multiplicitySpace_iff _).mp x.2 k i]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨x, hx, l, rfl⟩)
    · simp
    · intro u w _ _ hu hw
      rw [map_add]
      exact S.add_mem hu hw
    · intro c u _ hu
      rw [map_smul]
      exact S.smul_mem c hu
  have ha : ∀ v ∈ S, π (j a) v ∈ S := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, hx, i, rfl⟩
      exact Submodule.subset_span ⟨_, hY a x hx, i, rfl⟩
    · simp
    · intro u w _ _ hu hw
      rw [map_add]
      exact S.add_mem hu hw
    · intro c u _ hu
      rw [map_smul]
      exact S.smul_mem c hu
  intro v hv
  rw [map_mul, mul_apply_eq_comp]
  exact map_mem_topologicalClosure (π (j a)) ha (map_mem_topologicalClosure (π k) hk hv)

variable {π K τ} in
theorem coordinateClosure_le_orthogonal
    (hu : ∀ (k : K) (v w : E), ⟪π k v, π k w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hτu : ∀ k, τ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hτi : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ v ∈ W, τ k *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hd : d ≠ 0) {Y Y' : Submodule ℂ (multiplicitySpace π K τ)}
    (hYY' : ∀ x ∈ Y, ∀ y ∈ Y', ⟪x, y⟫_ℂ = 0) :
    coordinateClosure π K τ Y ≤ (coordinateClosure π K τ Y')ᗮ := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (Submodule.isClosed_orthogonal _)
  rintro _ ⟨x, hx, i, rfl⟩
  have hle : coordinateClosure π K τ Y' ≤ (ℂ ∙ (x : PiLp 2 (fun _ : Fin d => E)) i)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨y, hy, l, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have h := natCast_mul_inner_apply hu hτu hτi x.2 y.2 i l
    rw [← Submodule.coe_inner, hYY' x hx y hy, ite_self] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hd)
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro w hw
  have := hle hw
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
  rw [← inner_conj_symm, this, map_zero]

variable {π K τ} in
theorem eq_bot_of_coordinateClosure_eq_bot {Y : Submodule ℂ (multiplicitySpace π K τ)}
    (h : coordinateClosure π K τ Y = ⊥) : Y = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply Subtype.ext
  apply PiLp.ext
  intro i
  have := coord_mem_coordinateClosure hx i
  rw [h, Submodule.mem_bot] at this
  simpa using this

/-- **Irreducibility of the multiplicity space.** Let `π` be a topologically irreducible
representation of `G` on a Hilbert space, unitary on `K`, let `τ` be a unitary irreducible
matrix representation of `K`, and let `j : A →* G` have image commuting with `K` with
`G = j(A) K`. If the multiplicity space of `τ` in `π` is nonzero, it is topologically
irreducible under `A`. -/
theorem isTopologicallyIrreducible_multiplicityAction [CompleteSpace E] [TopologicalSpace G]
    [TopologicalSpace A]
    (hu : ∀ (k : K) (v w : E), ⟪π k v, π k w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π)
    (hτu : ∀ k, τ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hτi : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ v ∈ W, τ k *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hgen : ∀ g : G, ∃ (a : A) (k : K), g = j a * k)
    [hP : Nontrivial (multiplicitySpace π K τ)] :
    IsTopologicallyIrreducible (multiplicityAction π K τ j hcomm) := by
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := exists_ne (0 : multiplicitySpace π K τ)
    exact hx (Subtype.ext (PiLp.ext fun i => i.elim0))
  refine ⟨hP, fun Y hYc hYi => ?_⟩
  rcases hirr.2 _ (Submodule.isClosed_topologicalClosure _) (coordinateClosure_invariant hYi hgen)
    with h | h
  · exact Or.inl (eq_bot_of_coordinateClosure_eq_bot h)
  · right
    replace h : coordinateClosure π K τ Y = ⊤ := h
    have hle := coordinateClosure_le_orthogonal hu hτu hτi hd
      (Y := Yᗮ) (Y' := Y) fun y hy x hx => Submodule.inner_left_of_mem_orthogonal hx hy
    rw [h, Submodule.top_orthogonal_eq_bot, le_bot_iff] at hle
    have : CompleteSpace Y := hYc.completeSpace_coe
    exact Submodule.orthogonal_eq_bot_iff.mp (eq_bot_of_coordinateClosure_eq_bot hle)

end Langlands.Archimedean
