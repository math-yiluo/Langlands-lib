import Langlands.MathlibBase
import Langlands.Representation.Unitary.CompactIsometricAverage
import Langlands.Representation.Unitary.IsotypicPolynomialIdentity

/-!
# Finite-dimensional invariant subspaces for compact groups

Let `π` be a unitary representation, with continuous orbit maps, of a compact group `K` on a
complex Hilbert space `E`. For `v ∈ E` the operator

  `orbitAverage π v = ∫_K ⟪π k v, ·⟫ π k v dk`

(Haar probability measure `Langlands.Analysis.compactProbabilityHaar K`) is compact,
self-adjoint, commutes with every `π k`, and is nonzero when `v ≠ 0`. An eigenspace for a nonzero
eigenvalue is then a nonzero finite-dimensional invariant subspace
(`exists_finiteDimensional_invariant`). This is the argument of Folland, *A course in abstract
harmonic analysis*, 2nd ed. (2015), Lemma 5.1 and Theorem 5.2.

For a compact subgroup `K` of a topological group `G` and a unitary representation `π` of `G`
with continuous orbit maps on a nonzero Hilbert space, a nonzero invariant subspace of minimal
finite dimension, written in an orthonormal basis, gives an irreducible continuous unitary matrix
representation `τ` of `K` and a nonzero `K`-intertwiner from `τ` to `π`
(`exists_irreducible_intertwiner`).
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory InnerProductSpace
open scoped Matrix

namespace Langlands.CompactUnitary

section Average

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : K →* (E →L[ℂ] E))

local notation "μK" => Langlands.Analysis.compactProbabilityHaar K

/-- The rank-one operator `x ↦ ⟪π k v, x⟫ π k v` along the orbit of `v`. -/
def orbitRankOne (v : E) (k : K) : E →L[ℂ] E :=
  rankOne ℂ (π k v) (π k v)

variable {π}

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CompleteSpace E] in
theorem continuous_orbitRankOne (hcont : ∀ x, Continuous fun k => π k x) (v : E) :
    Continuous (orbitRankOne π v) := by
  change Continuous fun k =>
    ContinuousLinearMap.toSpanSingleton ℂ (π k v) ∘L innerSL ℂ (π k v)
  exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := E)).continuous.comp
    (hcont v)).clm_comp ((innerSL ℂ (E := E)).continuous.comp (hcont v))

omit [CompleteSpace E] in
theorem integrable_orbitRankOne (hcont : ∀ x, Continuous fun k => π k x) (v : E) :
    Integrable (orbitRankOne π v) μK :=
  (continuous_orbitRankOne hcont v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable (π)

/-- The average `∫_K ⟪π k v, ·⟫ π k v dk` of the rank-one operators along the orbit of `v`, for
the Haar probability measure of `K`. -/
def orbitAverage (v : E) : E →L[ℂ] E :=
  ∫ k, orbitRankOne π v k ∂μK

variable {π}

omit [CompleteSpace E] in
theorem orbitAverage_apply (hcont : ∀ x, Continuous fun k => π k x) (v x : E) :
    orbitAverage π v x = ∫ k, inner ℂ (π k v) x • π k v ∂μK := by
  rw [orbitAverage, ContinuousLinearMap.integral_apply (integrable_orbitRankOne hcont v)]
  rfl

theorem isCompactOperator_orbitAverage (hcont : ∀ x, Continuous fun k => π k x) (v : E) :
    IsCompactOperator (orbitAverage π v) := by
  have hconv : Convex ℝ {T : E →L[ℂ] E | IsCompactOperator T} := by
    intro S hS T hT a b _ _ _
    exact (hS.smul a).add (hT.smul b)
  refine hconv.integral_mem isClosed_setOfPred_isCompactOperator
    (Filter.Eventually.of_forall fun k => ?_) (integrable_orbitRankOne hcont v)
  change IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℂ (π k v) ∘L innerSL ℂ (π k v))
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (π k v))).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ (π k v))

theorem isSymmetric_orbitAverage (hcont : ∀ x, Continuous fun k => π k x) (v : E) :
    (orbitAverage π v : E →ₗ[ℂ] E).IsSymmetric := by
  intro x y
  have hF := integrable_orbitRankOne hcont v
  change inner ℂ (orbitAverage π v x) y = inner ℂ x (orbitAverage π v y)
  rw [orbitAverage, ContinuousLinearMap.integral_apply hF, ContinuousLinearMap.integral_apply hF,
    ← inner_conj_symm, ← integral_inner (hF.apply_continuousLinearMap x) y,
    ← integral_inner (hF.apply_continuousLinearMap y) x, ← integral_conj]
  congr 1
  funext k
  simp only [orbitRankOne, inner_right_rankOne_apply, map_mul, inner_conj_symm]
  ring

theorem orbitAverage_comm (hinner : ∀ k x y, inner ℂ (π k x) (π k y) = inner ℂ x y)
    (hcont : ∀ x, Continuous fun k => π k x) (v : E) (h : K) (x : E) :
    orbitAverage π v (π h x) = π h (orbitAverage π v x) := by
  have hF := integrable_orbitRankOne hcont v
  rw [orbitAverage, ContinuousLinearMap.integral_apply hF, ContinuousLinearMap.integral_apply hF,
    ← (π h).integral_comp_comm (hF.apply_continuousLinearMap x),
    ← integral_mul_left_eq_self (fun k => π h (orbitRankOne π v k x)) h⁻¹]
  congr 1
  funext k
  have hmul : ∀ a b : K, ∀ w, π (a * b) w = π a (π b w) := fun a b w => by
    rw [map_mul]
    rfl
  have hπ : ∀ w, π h (π h⁻¹ w) = w := fun w => by
    rw [← hmul, mul_inv_cancel, map_one]
    rfl
  simp only [orbitRankOne, rankOne_apply, hmul, map_smul, hπ]
  congr 1
  rw [← hinner h (π h⁻¹ (π k v)) x, hπ]

theorem inner_orbitAverage_self (hcont : ∀ x, Continuous fun k => π k x) (v : E) :
    inner ℂ v (orbitAverage π v v) = ((∫ k, ‖inner ℂ (π k v) v‖ ^ 2 ∂μK : ℝ) : ℂ) := by
  have hF := integrable_orbitRankOne hcont v
  rw [orbitAverage, ContinuousLinearMap.integral_apply hF,
    ← integral_inner (hF.apply_continuousLinearMap v) v, ← integral_complex_ofReal]
  congr 1
  funext k
  rw [orbitRankOne, inner_right_rankOne_apply, ← inner_conj_symm, RCLike.conj_mul]
  norm_cast

theorem orbitAverage_ne_zero (hcont : ∀ x, Continuous fun k => π k x) {v : E}
    (hv : v ≠ 0) : orbitAverage π v ≠ 0 := by
  intro h0
  have h := inner_orbitAverage_self hcont v
  rw [h0, show (0 : E →L[ℂ] E) v = 0 from rfl, inner_zero_right, eq_comm,
    Complex.ofReal_eq_zero] at h
  have hpos : 0 < ∫ k, ‖inner ℂ (π k v) v‖ ^ 2 ∂μK := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
      (((hcont v).inner continuous_const).norm.pow 2) (HasCompactSupport.of_compactSpace _)
      (fun k => by positivity) ?_
    simp [hv]
  exact hpos.ne' h

variable (π)

/-- **Compact groups have finite-dimensional invariant subspaces.** A unitary representation
with continuous orbit maps of a compact group on a nonzero complex Hilbert space
has a nonzero finite-dimensional invariant subspace: for some `v ≠ 0`, the eigenspace of
`orbitAverage π v` for a nonzero eigenvalue. -/
theorem exists_finiteDimensional_invariant [Nontrivial E]
    (hinner : ∀ k x y, inner ℂ (π k x) (π k y) = inner ℂ x y)
    (hcont : ∀ x, Continuous fun k => π k x) :
    ∃ V : Submodule ℂ E, V ≠ ⊥ ∧ FiniteDimensional ℂ V ∧ ∀ k, ∀ x ∈ V, π k x ∈ V := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hTc := isCompactOperator_orbitAverage hcont v
  obtain ⟨l, hl, hl0⟩ :
      ∃ l : ℂ, Module.End.HasEigenvalue (orbitAverage π v : E →ₗ[ℂ] E) l ∧ l ≠ 0 := by
    by_contra! h
    exact orbitAverage_ne_zero hcont hv
      ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hTc
        (isSymmetric_orbitAverage hcont v)).mp h)
  refine ⟨Module.End.eigenspace (orbitAverage π v : E →ₗ[ℂ] E) l, hl,
    ContinuousLinearMap.finite_dimensional_eigenspace hTc l hl0, ?_⟩
  intro k x hx
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  change orbitAverage π v (π k x) = l • π k x
  rw [orbitAverage_comm hinner hcont, show orbitAverage π v x = l • x from hx, map_smul]

end Average

section Subgroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The restriction of a representation by bounded operators to an invariant subspace. -/
def restrictHom {H : Type*} [Monoid H] (π : H →* (E →L[ℂ] E)) (V : Submodule ℂ E)
    (hV : ∀ h, ∀ x ∈ V, π h x ∈ V) : H →* Module.End ℂ V where
  toFun h := (π h : E →ₗ[ℂ] E).restrict (hV h)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp [LinearMap.restrict_apply]
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp [LinearMap.restrict_apply]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompleteSpace E]

/-- **A `K`-type occurs.** Let `π` be a unitary representation with continuous orbit maps of a
topological group `G` on a nonzero complex Hilbert space, and `K` a compact
subgroup. Then there are `d`, a continuous homomorphism `τ : K →* Matrix (Fin d) (Fin d) ℂ` with
unitary values and without invariant subspaces of `ℂ^d` other than `⊥` and `⊤`, and a nonzero
`K`-intertwiner `ℂ^d → E` from `τ` to `π`. -/
theorem exists_irreducible_intertwiner [Nontrivial E] (π : G →* (E →L[ℂ] E))
    (hinner : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hcont : ∀ x, Continuous fun g => π g x) (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    ∃ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ ∧
      (∀ k, τ k ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
      (∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ x ∈ W, τ k *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ∃ T ∈ Langlands.Archimedean.intertwiners π K d τ, T ≠ 0 := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let πK : K →* (E →L[ℂ] E) := π.comp K.subtype
  have hex : ∃ n, ∃ V : Submodule ℂ E, V ≠ ⊥ ∧ FiniteDimensional ℂ V ∧
      (∀ k : K, ∀ x ∈ V, π k x ∈ V) ∧ Module.finrank ℂ V = n := by
    obtain ⟨V, hV0, hVf, hVi⟩ := exists_finiteDimensional_invariant πK (fun k => hinner k)
      (fun x => (hcont x).comp continuous_subtype_val)
    exact ⟨_, V, hV0, hVf, hVi, rfl⟩
  obtain ⟨V, hV0, hVf, hVi, hVn⟩ := Nat.find_spec hex
  have hmin : ∀ W : Submodule ℂ E, W ≤ V → W ≠ ⊥ → (∀ k : K, ∀ x ∈ W, π k x ∈ W) → W = V := by
    intro W hWV hW0 hWi
    have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWV
    refine Submodule.eq_of_le_of_finrank_le hWV ?_
    rw [hVn]
    exact Nat.find_min' hex ⟨W, hW0, inferInstance, hWi, rfl⟩
  have := hVf
  let d := Module.finrank ℂ V
  let b : OrthonormalBasis (Fin d) ℂ V := stdOrthonormalBasis ℂ V
  let ρV : K →* Module.End ℂ V := restrictHom πK V hVi
  let τ : K →* Matrix (Fin d) (Fin d) ℂ :=
    (LinearMap.toMatrixAlgEquiv b.toBasis).toMonoidHom.comp ρV
  have hτ : ∀ k i j, τ k i j = inner ℂ ((b i : V) : E) (π k (b j)) := by
    intro k i j
    change LinearMap.toMatrixAlgEquiv b.toBasis (ρV k) i j = _
    rw [LinearMap.toMatrixAlgEquiv_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, Submodule.coe_inner]
    rfl
  have hπmul : ∀ a b : K, ∀ w, π (a * b : K) w = π a (π b w) := fun a b w => by
    rw [Subgroup.coe_mul, map_mul]
    rfl
  have hπinv : ∀ (a : K) w, π (a⁻¹ : K) (π a w) = w := fun a w => by
    rw [← hπmul, inv_mul_cancel, Subgroup.coe_one, map_one]
    rfl
  have hstar : ∀ k : K, star (τ k) = τ k⁻¹ := by
    intro k
    ext i j
    rw [Matrix.star_apply, hτ, hτ, ← inner_conj_symm, RCLike.star_def, starRingEnd_self_apply,
      ← hinner (k⁻¹ : K), hπinv]
  let T : (Fin d → ℂ) →ₗ[ℂ] E := V.subtype ∘ₗ b.toBasis.equivFun.symm.toLinearMap
  have hT : ∀ (k : K) x, T (τ k *ᵥ x) = π k (T x) := by
    intro k x
    obtain ⟨y, rfl⟩ := b.toBasis.equivFun.surjective x
    have h1 : τ k *ᵥ b.toBasis.equivFun y = b.toBasis.equivFun (ρV k y) := by
      simp only [Module.Basis.equivFun_apply]
      exact LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis (ρV k) y
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, h1, LinearEquiv.symm_apply_apply,
      Submodule.subtype_apply]
    rfl
  have hTinj : Function.Injective T :=
    V.injective_subtype.comp b.toBasis.equivFun.symm.injective
  refine ⟨d, τ, ?_, ?_, ?_, T, fun k x => hT k x, ?_⟩
  · refine continuous_matrix fun i j => ?_
    simp only [hτ]
    exact continuous_const.inner ((hcont _).comp continuous_subtype_val)
  · intro k
    rw [Matrix.mem_unitaryGroup_iff, hstar, ← map_mul, mul_inv_cancel, map_one]
  · intro W hW
    by_cases hW0 : W = ⊥
    · exact Or.inl hW0
    right
    have hmap : W.map T = V := by
      refine hmin _ ?_ ?_ ?_
      · rintro _ ⟨w, -, rfl⟩
        exact (b.toBasis.equivFun.symm w).2
      · intro h
        exact hW0 (Submodule.map_injective_of_injective hTinj (h.trans (Submodule.map_bot T).symm))
      · rintro k _ ⟨w, hw, rfl⟩
        exact ⟨τ k *ᵥ w, hW k w hw, hT k w⟩
    refine eq_top_iff.mpr fun x _ => ?_
    have hx : T x ∈ W.map T := hmap ▸ (b.toBasis.equivFun.symm x).2
    obtain ⟨w, hw, hwx⟩ := hx
    exact hTinj hwx ▸ hw
  · intro h
    rw [← Submodule.nontrivial_iff_ne_bot] at hV0
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    apply hw
    have := congrArg (fun S : (Fin d → ℂ) →ₗ[ℂ] E => S (b.toBasis.equivFun w)) h
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Submodule.subtype_apply, LinearMap.zero_apply] at this
    exact Subtype.ext this

end Subgroup

end Langlands.CompactUnitary
