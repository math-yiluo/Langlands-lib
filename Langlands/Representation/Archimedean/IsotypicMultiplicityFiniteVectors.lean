import Langlands.Representation.Archimedean.IsotypicMultiplicitySpace
import Langlands.Representation.Archimedean.ContinuousFiniteVectorsGKModule

/-!
# Finite vectors and the Lie action on a multiplicity space

Let `π : G →* (E →L[ℂ] E)` act on a complex inner product space `E`, let `K ≤ G`, and let
`τ : K →* Matrix (Fin m) (Fin m) ℂ`. The module `IsotypicMultiplicitySpace` defines the
multiplicity space `multiplicitySpace π K τ`, the tuples `(x_i)` of `E` with
`π(k) x_j = ∑_i τ(k)_{ij} x_i`, which realizes the `K`-intertwiners from `τ` to `π`, and the
action `multiplicityAction π K τ j hcomm` on it of a group `A` mapped to `G` by `j` with image
commuting with `K`. This file adds three things.

* **Matrix types of subspaces.** For a finite-dimensional subspace `F ≤ E` stable under `π(K)`
  with an orthonormal basis `b`, `subspaceMatrixHom π K b hF` is the homomorphism
  `k ↦ (⟪b_i, π(k) b_j⟫)_{ij}`. It is unitary if `π` is unitary on `K`
  (`subspaceMatrixHom_mem_unitaryGroup`), and irreducible if `F` has no `π(K)`-stable subspace
  other than `0` and `F` (`subspaceMatrixHom_irreducible`). The map `subspaceEval b x` sends
  `b_j` to `x_j`; it intertwines `π(K)` on `F` when `x` lies in the multiplicity space of the
  matrix type (`subspaceEval_apply_action`), and every linear map `T` intertwining `π(K)` on `F`
  gives the tuple `(T b_j)` of that multiplicity space (`mem_multiplicitySpace_of_intertwining`),
  from which `subspaceEval` recovers `T` on `F` (`subspaceEval_eq_of_mem`).
* **Finite vectors.** For subgroups `K₀ ≤ G` and `K₁ ≤ A`, a `K₁`-finite tuple of the
  multiplicity space has `K₀`-finite coordinates if every element of `K₀` is `j(a) c` with
  `a ∈ K₁` and `c ∈ K` (`coord_mem_continuousFinite`); a tuple with `K₀`-finite coordinates is
  `K₁`-finite if `j(K₁) ≤ K₀` (`mem_continuousFinite_of_coord`).
* **The Lie action.** A Lie algebra action `πV` on the `K₀`-finite vectors of `E` that commutes
  with `π(K)` acts coordinatewise on the `K₁`-finite tuples (`multiplicityLieAction`). Derivatives
  of orbit maps in `E` give derivatives of orbit maps in the multiplicity space
  (`hasDerivAt_multiplicityAction`), and under the hypotheses of
  `HarishChandraPair.isGKModule_continuousFinite` on `E` the `K₁`-finite tuples form a
  `(𝔤, K)`-module (`isGKModule_multiplicityFinite`).

See `IsotypicMultiplicityFiniteVectors.md`.
-/

noncomputable section

open Filter Topology

open scoped InnerProductSpace Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (π : G →* (E →L[ℂ] E)) (K : Subgroup G)

/-! ## The matrix type of an invariant finite-dimensional subspace -/

section MatrixType

variable {F : Submodule ℂ E} {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ F)

/-- A vector of `F` is the sum of its coordinates in an orthonormal basis of `F`. -/
theorem eq_sum_inner_smul_of_mem {v : E} (hv : v ∈ F) :
    v = ∑ i, ⟪(b i : E), v⟫_ℂ • (b i : E) := by
  have h := congrArg ((↑) : F → E) (b.sum_repr' ⟨v, hv⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at h
  exact h.symm

theorem inner_basis_basis (i j : Fin m) :
    ⟪(b i : E), (b j : E)⟫_ℂ = if i = j then 1 else 0 := by
  rw [← Submodule.coe_inner]
  exact orthonormal_iff_ite.mp b.orthonormal i j

/-- The matrix coefficients `⟪b_i, π(k) b_j⟫` of `π(k)` in the orthonormal basis `b` of `F`. -/
def subspaceMatrix (k : K) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => ⟪(b i : E), π k (b j : E)⟫_ℂ

theorem subspaceMatrix_apply (k : K) (i j : Fin m) :
    subspaceMatrix π K b k i j = ⟪(b i : E), π k (b j : E)⟫_ℂ :=
  rfl

variable {π K} (hF : ∀ (k : K) (v : E), v ∈ F → π k v ∈ F)

include hF in
theorem apply_basis_eq_sum (k : K) (j : Fin m) :
    π k (b j : E) = ∑ i, subspaceMatrix π K b k i j • (b i : E) :=
  eq_sum_inner_smul_of_mem b (hF k _ (b j).2)

variable (π K) in
/-- **The matrix type of `F`**: `k ↦ (⟪b_i, π(k) b_j⟫)_{ij}`, a homomorphism when `F` is stable
under `π(K)`. -/
def subspaceMatrixHom : K →* Matrix (Fin m) (Fin m) ℂ where
  toFun := subspaceMatrix π K b
  map_one' := by
    ext i j
    simp only [subspaceMatrix_apply, OneMemClass.coe_one, map_one, one_apply_eq_self,
      inner_basis_basis, Matrix.one_apply]
  map_mul' k k' := by
    ext i j
    have h : π ((k * k' : K) : G) (b j : E) = π k (π k' (b j : E)) := by
      rw [Subgroup.coe_mul, map_mul]
      rfl
    show ⟪(b i : E), π ((k * k' : K) : G) (b j : E)⟫_ℂ =
      ∑ l, subspaceMatrix π K b k i l * subspaceMatrix π K b k' l j
    rw [h]
    conv_lhs => rw [apply_basis_eq_sum b hF k' j]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
    rfl

theorem subspaceMatrixHom_apply (k : K) (i j : Fin m) :
    subspaceMatrixHom π K b hF k i j = ⟪(b i : E), π k (b j : E)⟫_ℂ :=
  rfl

include hF in
theorem apply_basis_eq_sum_hom (k : K) (j : Fin m) :
    π k (b j : E) = ∑ i, subspaceMatrixHom π K b hF k i j • (b i : E) :=
  apply_basis_eq_sum b hF k j

/-- The matrix type of `F` is unitary if `π` is unitary on `K`. -/
theorem subspaceMatrixHom_mem_unitaryGroup
    (hu : ∀ (k : K) (v w : E), ⟪π k v, π k w⟫_ℂ = ⟪v, w⟫_ℂ) (k : K) :
    subspaceMatrixHom π K b hF k ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  have hstar : star (subspaceMatrixHom π K b hF k) = subspaceMatrixHom π K b hF k⁻¹ := by
    ext i j
    rw [Matrix.star_apply, subspaceMatrixHom_apply, subspaceMatrixHom_apply]
    have hinv : π k (π (k⁻¹ : K) (b j : E)) = (b j : E) := by
      have h1 : π (k : G) * π ((k⁻¹ : K) : G) = 1 := by
        rw [← map_mul, ← Subgroup.coe_mul, mul_inv_cancel, OneMemClass.coe_one, map_one]
      exact congrArg (fun T : E →L[ℂ] E => T (b j : E)) h1
    calc star ⟪(b j : E), π k (b i : E)⟫_ℂ = ⟪π k (b i : E), (b j : E)⟫_ℂ :=
          inner_conj_symm _ _
      _ = ⟪π k (b i : E), π k (π (k⁻¹ : K) (b j : E))⟫_ℂ := by rw [hinv]
      _ = ⟪(b i : E), π (k⁻¹ : K) (b j : E)⟫_ℂ := hu _ _ _
  rw [Matrix.mem_unitaryGroup_iff, hstar, ← map_mul, mul_inv_cancel, map_one]

/-- The synthesis map `v ↦ ∑_i v_i b_i` from coordinates to `E`. -/
def subspaceSynthesis : (Fin m → ℂ) →ₗ[ℂ] E :=
  Fintype.linearCombination ℂ fun i => (b i : E)

theorem subspaceSynthesis_apply (v : Fin m → ℂ) :
    subspaceSynthesis b v = ∑ i, v i • (b i : E) :=
  Fintype.linearCombination_apply ℂ _ v

theorem subspaceSynthesis_injective : Function.Injective (subspaceSynthesis b) := by
  intro v w h
  funext i
  have hv := congrArg (fun y => ⟪(b i : E), y⟫_ℂ) h
  simp only [subspaceSynthesis_apply, inner_sum, inner_smul_right, inner_basis_basis, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hv
  exact hv

theorem subspaceSynthesis_mem (v : Fin m → ℂ) : subspaceSynthesis b v ∈ F := by
  rw [subspaceSynthesis_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2

include hF in
theorem apply_subspaceSynthesis (k : K) (v : Fin m → ℂ) :
    π k (subspaceSynthesis b v) = subspaceSynthesis b (subspaceMatrixHom π K b hF k *ᵥ v) := by
  simp only [subspaceSynthesis_apply, map_sum, map_smul, apply_basis_eq_sum_hom b hF k,
    Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

/-- The matrix type of `F` is irreducible if `F` has no `π(K)`-stable subspace other than `0`
and `F`. -/
theorem subspaceMatrixHom_irreducible
    (hFirr : ∀ S : Submodule ℂ E, S ≤ F → (∀ (k : K) (v : E), v ∈ S → π k v ∈ S) →
      S = ⊥ ∨ S = F)
    (W : Submodule ℂ (Fin m → ℂ))
    (hW : ∀ k, ∀ v ∈ W, subspaceMatrixHom π K b hF k *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have hle : W.map (subspaceSynthesis b) ≤ F := by
    rintro _ ⟨v, -, rfl⟩
    exact subspaceSynthesis_mem b v
  have hstab : ∀ (k : K) (y : E), y ∈ W.map (subspaceSynthesis b) →
      π k y ∈ W.map (subspaceSynthesis b) := by
    rintro k _ ⟨v, hv, rfl⟩
    exact ⟨_, hW k v hv, (apply_subspaceSynthesis b hF k v).symm⟩
  rcases hFirr _ hle hstab with h | h
  · left
    exact Submodule.map_injective_of_injective (subspaceSynthesis_injective b)
      (h.trans (Submodule.map_bot _).symm)
  · right
    refine eq_top_iff.mpr fun v _ => ?_
    have : subspaceSynthesis b v ∈ W.map (subspaceSynthesis b) := by
      rw [h]
      exact subspaceSynthesis_mem b v
    obtain ⟨w, hw, hwv⟩ := this
    rwa [← subspaceSynthesis_injective b hwv]

end MatrixType

/-! ## Evaluation of a tuple on the subspace -/

section Evaluation

variable {π K} {F : Submodule ℂ E} {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ F)
  (hF : ∀ (k : K) (v : E), v ∈ F → π k v ∈ F)

/-- The linear map `y ↦ ∑_j ⟪b_j, y⟫ x_j` from `E` to `E` attached to a tuple `x`. On `F` it
sends `b_j` to `x_j`. -/
def subspaceEval (x : PiLp 2 (fun _ : Fin m => E)) : E →ₗ[ℂ] E where
  toFun y := ∑ j, ⟪(b j : E), y⟫_ℂ • x j
  map_add' y y' := by
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem subspaceEval_apply (x : PiLp 2 (fun _ : Fin m => E)) (y : E) :
    subspaceEval b x y = ∑ j, ⟪(b j : E), y⟫_ℂ • x j :=
  rfl

theorem subspaceEval_basis (x : PiLp 2 (fun _ : Fin m => E)) (j : Fin m) :
    subspaceEval b x (b j : E) = x j := by
  simp only [subspaceEval_apply, inner_basis_basis, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

include hF in
/-- For `x` in the multiplicity space of the matrix type of `F`, `subspaceEval x` intertwines
`π(k)` on `F`. -/
theorem subspaceEval_apply_action {x : PiLp 2 (fun _ : Fin m => E)}
    (hx : x ∈ multiplicitySpace π K (subspaceMatrixHom π K b hF)) (k : K) {y : E} (hy : y ∈ F) :
    subspaceEval b x (π k y) = π k (subspaceEval b x y) := by
  rw [eq_sum_inner_smul_of_mem b hy]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [apply_basis_eq_sum_hom b hF k l, map_sum]
  simp only [map_smul, subspaceEval_basis]
  exact ((mem_multiplicitySpace_iff x).mp hx k l).symm

include hF in
/-- The values of a `K`-intertwiner on an orthonormal basis of `F` lie in the multiplicity
space of the matrix type of `F`. -/
theorem mem_multiplicitySpace_of_intertwining (T : E →ₗ[ℂ] E)
    (hT : ∀ (k : K) (y : E), y ∈ F → T (π k y) = π k (T y)) :
    (WithLp.toLp 2 fun j => T (b j : E) : PiLp 2 (fun _ : Fin m => E)) ∈
      multiplicitySpace π K (subspaceMatrixHom π K b hF) := by
  intro k j
  change π k (T (b j : E)) = ∑ i, subspaceMatrixHom π K b hF k i j • T (b i : E)
  rw [← hT k _ (b j).2, apply_basis_eq_sum_hom b hF k j, map_sum]
  simp only [map_smul]

theorem subspaceEval_eq_of_mem (T : E →ₗ[ℂ] E) {y : E} (hy : y ∈ F) :
    subspaceEval b (WithLp.toLp 2 fun j => T (b j : E)) y = T y := by
  conv_rhs => rw [eq_sum_inner_smul_of_mem b hy]
  rw [subspaceEval_apply, map_sum]
  simp only [map_smul]

end Evaluation

/-! ## Finite vectors of the multiplicity space -/

section Finite

variable {π K} {m : ℕ} {τ : K →* Matrix (Fin m) (Fin m) ℂ}
  {A : Type*} [Group A] {j : A →* G} {hcomm : ∀ (a : A) (k : K), j a * k = k * j a}
  {K₀ : Subgroup G} {K₁ : Subgroup A}

/-- The coordinates of a `K₁`-finite tuple of the multiplicity space are `K₀`-finite, if every
element of `K₀` is `j(a) c` with `a ∈ K₁` and `c ∈ K`. -/
theorem coord_mem_continuousFinite
    (hgen : ∀ k ∈ K₀, ∃ a ∈ K₁, ∃ c ∈ K, k = j a * c)
    {x : multiplicitySpace π K τ}
    (hx : x ∈ (continuousFinite ((multiplicityAction π K τ j hcomm).comp K₁.subtype)).toSubmodule)
    (i : Fin m) :
    (x : PiLp 2 (fun _ : Fin m => E)) i ∈ (continuousFinite (π.comp K₀.subtype)).toSubmodule := by
  let ρP := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
    ((multiplicityAction π K τ j hcomm).comp K₁.subtype)
  let ρ₀ := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (π.comp K₀.subtype)
  let coord : Fin m → (multiplicitySpace π K τ →ₗ[ℂ] E) := fun l =>
    (PiLp.proj 2 (fun _ : Fin m => E) l).toLinearMap ∘ₗ (multiplicitySpace π K τ).subtype
  let Z : Submodule ℂ E := ⨆ l, (FiniteVectors.orbitSpan ρP x).map (coord l)
  have hfin : Module.Finite ℂ (FiniteVectors.orbitSpan ρP x) := hx
  have hZ : Module.Finite ℂ Z := by
    have : ∀ l, Module.Finite ℂ ((FiniteVectors.orbitSpan ρP x).map (coord l)) :=
      fun l => Module.Finite.map _ _
    exact Submodule.finite_iSup _
  have hle : FiniteVectors.orbitSpan ρ₀ ((x : PiLp 2 (fun _ : Fin m => E)) i) ≤ Z := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨a, ha, c, hc, rfl⟩ := hgen k hk
    change π (j a * c) ((x : PiLp 2 (fun _ : Fin m => E)) i) ∈ Z
    rw [map_mul]
    change π (j a) (π c ((x : PiLp 2 (fun _ : Fin m => E)) i)) ∈ Z
    have hxc := (mem_multiplicitySpace_iff _).mp x.2 ⟨c, hc⟩ i
    change π c _ = _ at hxc
    rw [hxc, map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.mem_iSup_of_mem l ⟨ρP ⟨a, ha⟩ x, FiniteVectors.action_mem_orbitSpan _ _ _, ?_⟩
    rfl
  exact Submodule.finiteDimensional_of_le hle

/-- A tuple of the multiplicity space with `K₀`-finite coordinates is `K₁`-finite, if `j`
maps `K₁` into `K₀`. -/
theorem mem_continuousFinite_of_coord (hj : ∀ a ∈ K₁, j a ∈ K₀)
    {x : multiplicitySpace π K τ}
    (hx : ∀ i, (x : PiLp 2 (fun _ : Fin m => E)) i ∈
      (continuousFinite (π.comp K₀.subtype)).toSubmodule) :
    x ∈ (continuousFinite ((multiplicityAction π K τ j hcomm).comp K₁.subtype)).toSubmodule := by
  let ρP := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
    ((multiplicityAction π K τ j hcomm).comp K₁.subtype)
  let ρ₀ := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (π.comp K₀.subtype)
  let Z : Submodule ℂ E := ⨆ i, FiniteVectors.orbitSpan ρ₀ ((x : PiLp 2 (fun _ : Fin m => E)) i)
  have hZ : Module.Finite ℂ Z := by
    have : ∀ i, Module.Finite ℂ
        (FiniteVectors.orbitSpan ρ₀ ((x : PiLp 2 (fun _ : Fin m => E)) i)) := hx
    exact Submodule.finite_iSup _
  let S : Submodule ℂ (multiplicitySpace π K τ) :=
    { carrier := {y | ∀ i, (y : PiLp 2 (fun _ : Fin m => E)) i ∈ Z}
      zero_mem' := fun i => Z.zero_mem
      add_mem' := fun hy hy' i => Z.add_mem (hy i) (hy' i)
      smul_mem' := fun c y hy i => Z.smul_mem c (hy i) }
  have hS : Module.Finite ℂ S := by
    let f : S →ₗ[ℂ] (Fin m → Z) :=
      { toFun := fun y i => ⟨((y : multiplicitySpace π K τ) : PiLp 2 (fun _ : Fin m => E)) i,
          y.2 i⟩
        map_add' := fun y y' => rfl
        map_smul' := fun c y => rfl }
    refine Module.Finite.of_injective f fun y y' h => ?_
    refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
    exact congrArg Subtype.val (congrFun h i)
  have hle : FiniteVectors.orbitSpan ρP x ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨a, ha⟩, rfl⟩ i
    refine Submodule.mem_iSup_of_mem i ?_
    exact FiniteVectors.action_mem_orbitSpan ρ₀ ⟨j a, hj a ha⟩ _
  exact Submodule.finiteDimensional_of_le hle

end Finite

/-! ## The Lie action on the finite vectors of the multiplicity space -/

section LieAction

variable {π K} {m : ℕ} {τ : K →* Matrix (Fin m) (Fin m) ℂ}
  {A : Type*} [Group A] {j : A →* G} {hcomm : ∀ (a : A) (k : K), j a * k = k * j a}
  {K₀ : Subgroup G} {K₁ : Subgroup A}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  (hgen : ∀ k ∈ K₀, ∃ a ∈ K₁, ∃ c ∈ K, k = j a * c)

/-- The `i`-th coordinate of a `K₁`-finite tuple of the multiplicity space, as a `K₀`-finite
vector of `E`. -/
def finiteCoord (i : Fin m) :
    (continuousFinite ((multiplicityAction π K τ j hcomm).comp K₁.subtype)).toSubmodule →ₗ[ℂ]
      (continuousFinite (π.comp K₀.subtype)).toSubmodule where
  toFun x := ⟨((x : multiplicitySpace π K τ) : PiLp 2 (fun _ : Fin m => E)) i,
    coord_mem_continuousFinite hgen x.2 i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finiteCoord_coe (i : Fin m)
    (x : (continuousFinite ((multiplicityAction π K τ j hcomm).comp K₁.subtype)).toSubmodule) :
    (finiteCoord hgen i x : E) = ((x : multiplicitySpace π K τ) : PiLp 2 (fun _ : Fin m => E)) i :=
  rfl

theorem ext_finiteCoord
    {x y : (continuousFinite ((multiplicityAction π K τ j hcomm).comp K₁.subtype)).toSubmodule}
    (h : ∀ i, finiteCoord hgen i x = finiteCoord hgen i y) : x = y :=
  Subtype.ext (Subtype.ext (PiLp.ext fun i => congrArg Subtype.val (h i)))

variable (hj : ∀ a ∈ K₁, j a ∈ K₀)
  (πV : L →ₗ⁅ℂ⁆ Module.End ℂ (continuousFinite (π.comp K₀.subtype)).toSubmodule)
  (hπV : ∀ (k : K) (Y : L) (v w : (continuousFinite (π.comp K₀.subtype)).toSubmodule),
    (w : E) = π k v → (πV Y w : E) = π k (πV Y v))

include hπV in
/-- Applying `πV(Y)` to every coordinate of a `K₁`-finite tuple of the multiplicity space gives a
tuple of the multiplicity space, since `πV(Y)` commutes with `π(K)`. -/
theorem lie_mem_multiplicitySpace (Y : L)
    (x : (continuousFinite ((multiplicityAction π K τ j hcomm).comp K₁.subtype)).toSubmodule) :
    (WithLp.toLp 2 fun i => (πV Y (finiteCoord hgen i x) : E) : PiLp 2 (fun _ : Fin m => E)) ∈
      multiplicitySpace π K τ := by
  intro k i
  change π k (πV Y (finiteCoord hgen i x) : E) = ∑ l, τ k l i • (πV Y (finiteCoord hgen l x) : E)
  have hw : ((∑ l, τ k l i • finiteCoord hgen l x :
      (continuousFinite (π.comp K₀.subtype)).toSubmodule) : E) = π k (finiteCoord hgen i x : E) := by
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact ((mem_multiplicitySpace_iff _).mp (x : multiplicitySpace π K τ).2 k i).symm
  rw [← hπV k Y _ _ hw, map_sum]
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]

/-- **The Lie operator on the finite vectors of the multiplicity space**: `Y` acts on a
`K₁`-finite tuple `(x_i)` by `(πV(Y) x_i)`. -/
def multiplicityLieOperator (Y : L) :
    Module.End ℂ (continuousFinite ((multiplicityAction π K τ j hcomm).comp K₁.subtype)).toSubmodule
    where
  toFun x := ⟨⟨_, lie_mem_multiplicitySpace hgen πV hπV Y x⟩,
    mem_continuousFinite_of_coord hj fun i => (πV Y (finiteCoord hgen i x)).2⟩
  map_add' x y := by
    refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
    change (πV Y (finiteCoord hgen i (x + y)) : E) =
      (πV Y (finiteCoord hgen i x) : E) + (πV Y (finiteCoord hgen i y) : E)
    rw [map_add, map_add]
    rfl
  map_smul' c x := by
    refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
    change (πV Y (finiteCoord hgen i (c • x)) : E) = c • (πV Y (finiteCoord hgen i x) : E)
    rw [map_smul, map_smul]
    rfl

theorem finiteCoord_multiplicityLieOperator (Y : L) (i : Fin m)
    (x : (continuousFinite ((multiplicityAction π K τ j hcomm).comp K₁.subtype)).toSubmodule) :
    finiteCoord hgen i (multiplicityLieOperator hgen hj πV hπV Y x) = πV Y (finiteCoord hgen i x) :=
  rfl

/-- **The Lie action on the finite vectors of the multiplicity space**, coordinatewise from the
Lie action `πV` on the `K₀`-finite vectors of `E`. -/
def multiplicityLieAction : L →ₗ⁅ℂ⁆
    Module.End ℂ (continuousFinite ((multiplicityAction π K τ j hcomm).comp K₁.subtype)).toSubmodule
    where
  toFun := multiplicityLieOperator hgen hj πV hπV
  map_add' Y Z := LinearMap.ext fun x => Subtype.ext (Subtype.ext (PiLp.ext fun i => by
    change (πV (Y + Z) (finiteCoord hgen i x) : E) =
      (πV Y (finiteCoord hgen i x) : E) + (πV Z (finiteCoord hgen i x) : E)
    rw [map_add πV Y Z]
    rfl))
  map_smul' c Y := LinearMap.ext fun x => Subtype.ext (Subtype.ext (PiLp.ext fun i => by
    change (πV (c • Y) (finiteCoord hgen i x) : E) = c • (πV Y (finiteCoord hgen i x) : E)
    rw [map_smul πV c Y]
    rfl))
  map_lie' {Y Z} := LinearMap.ext fun x => Subtype.ext (Subtype.ext (PiLp.ext fun i => by
    change (πV ⁅Y, Z⁆ (finiteCoord hgen i x) : E) =
      (πV Y (πV Z (finiteCoord hgen i x)) : E) - (πV Z (πV Y (finiteCoord hgen i x)) : E)
    rw [πV.map_lie Y Z]
    rfl))

theorem finiteCoord_multiplicityLieAction (Y : L) (i : Fin m)
    (x : (continuousFinite ((multiplicityAction π K τ j hcomm).comp K₁.subtype)).toSubmodule) :
    finiteCoord hgen i (multiplicityLieAction hgen hj πV hπV Y x) = πV Y (finiteCoord hgen i x) :=
  rfl

/-- **Derivatives on the multiplicity space.** If along the curve `γ` in `A` the orbit maps
`t ↦ π(j(γ t)) v` of the `K₀`-finite vectors have derivative `πV(Y) v` at `0`, then the orbit
maps of the `K₁`-finite tuples of the multiplicity space have derivative given by the Lie
action. -/
theorem hasDerivAt_multiplicityAction (γ : ℝ → A) (Y : L)
    (hγ : ∀ v : (continuousFinite (π.comp K₀.subtype)).toSubmodule,
      HasDerivAt (fun t => π (j (γ t)) (v : E)) (πV Y v : E) 0)
    (x : (continuousFinite ((multiplicityAction π K τ j hcomm).comp K₁.subtype)).toSubmodule) :
    HasDerivAt (fun t => multiplicityAction π K τ j hcomm (γ t) (x : multiplicitySpace π K τ))
      (multiplicityLieAction hgen hj πV hπV Y x : multiplicitySpace π K τ) 0 := by
  have hpi : HasDerivAt (fun t => fun i => π (j (γ t)) (finiteCoord hgen i x : E))
      (fun i => (πV Y (finiteCoord hgen i x) : E)) 0 :=
    hasDerivAt_pi.mpr fun i => hγ (finiteCoord hgen i x)
  have hL : HasDerivAt (fun t => (WithLp.toLp 2 fun i => π (j (γ t)) (finiteCoord hgen i x : E) :
      PiLp 2 (fun _ : Fin m => E))) (WithLp.toLp 2 fun i => (πV Y (finiteCoord hgen i x) : E)) 0 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => E)).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
  have h := hasDerivAt_iff_tendsto_slope.mp hL
  refine hasDerivAt_iff_tendsto_slope.mpr (tendsto_subtype_rng.mpr ?_)
  exact h.congr fun t => rfl

end LieAction

/-! ## The `(𝔤, K)`-module of finite vectors of the multiplicity space -/

section GKModule

variable {π K} {m : ℕ} {τ : K →* Matrix (Fin m) (Fin m) ℂ}
  {A : Type*} [Group A] {j : A →* G} {hcomm : ∀ (a : A) (k : K), j a * k = k * j a}
  {K₀ : Subgroup G} {K₁ : Subgroup A}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  (hgen : ∀ k ∈ K₀, ∃ a ∈ K₁, ∃ c ∈ K, k = j a * c) (hj : ∀ a ∈ K₁, j a ∈ K₀)
  (πV : L →ₗ⁅ℂ⁆ Module.End ℂ (continuousFinite (π.comp K₀.subtype)).toSubmodule)
  (hπV : ∀ (k : K) (Y : L) (v w : (continuousFinite (π.comp K₀.subtype)).toSubmodule),
    (w : E) = π k v → (πV Y w : E) = π k (πV Y v))

/-- **The finite vectors of the multiplicity space form a `(𝔤, K)`-module.** Let `P` be a
Harish-Chandra pair for `K₁ ≤ A`, let `a ↦ π(j a) v` be continuous on `A`, and let the Lie action
`πV` on the `K₀`-finite vectors of `E` commute with `π(K)`, differentiate the orbit maps along
the tangent curves of `P`, and satisfy `π(j a) πV(Y) v = πV(Ad(a) Y) π(j a) v` for `a ∈ K₁`.
Then the `K₁`-finite vectors of the multiplicity space, with the coordinatewise Lie action, form
a `(𝔤, K)`-module for `P`. -/
theorem isGKModule_multiplicityFinite [TopologicalSpace A] (P : HarishChandraPair K₁ L)
    (hcont : ∀ v : E, Continuous fun a : A => π (j a) v)
    (hderiv : ∀ (γ : ℝ → K₁) (Y : L), P.IsTangent γ Y →
      ∀ v : (continuousFinite (π.comp K₀.subtype)).toSubmodule,
        HasDerivAt (fun t => π (j (γ t)) (v : E)) (πV Y v : E) 0)
    (had : ∀ (a : K₁) (Y : L) (v w : (continuousFinite (π.comp K₀.subtype)).toSubmodule),
      (w : E) = π (j a) v → π (j a) (πV Y v : E) = (πV (P.ad a Y) w : E)) :
    P.IsGKModule
      (continuousFinite ((multiplicityAction π K τ j hcomm).comp K₁.subtype)).toRepresentation
      (multiplicityLieAction hgen hj πV hπV) := by
  refine HarishChandraPair.isGKModule_continuousFinite P (fun x => ?_)
    (multiplicityLieAction hgen hj πV hπV)
    (fun γ Y hγ x => hasDerivAt_multiplicityAction hgen hj πV hπV (fun t => (γ t : A)) Y
      (hderiv γ Y hγ) x) (fun a Y x => ?_)
  · refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_pi fun i => ?_))
    exact (hcont _).comp continuous_subtype_val
  · refine Subtype.ext (PiLp.ext fun i => ?_)
    change π (j a) (πV Y (finiteCoord hgen i x) : E) =
      (πV (P.ad a Y) (finiteCoord hgen i ((continuousFinite
        ((multiplicityAction π K τ j hcomm).comp K₁.subtype)).toRepresentation a x)) : E)
    exact had a Y _ _ rfl

end GKModule

end Langlands.Archimedean
