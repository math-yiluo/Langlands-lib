import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.Archimedean.GKModule
import Langlands.Representation.Plancherel.FiniteMatrixOpennessProof
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A Hilbert representation tensored with a matrix type -/

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}

local notation "H" => PiLp 2 (fun _ : Fin m => E)

/-- The operator `A ⊗ T` on the Hilbert sum of `m` copies of `E`: the `i`-th
coordinate of the image of `x` is `∑ l, A i l • T (x l)`. -/
def matrixTensorOperator (A : Matrix (Fin m) (Fin m) ℂ) (T : E →L[ℂ] E) : H →L[ℂ] H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => E)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => ∑ l, A i l • (T ∘L PiLp.proj 2 (fun _ : Fin m => E) l))

theorem matrixTensorOperator_apply (A : Matrix (Fin m) (Fin m) ℂ) (T : E →L[ℂ] E) (x : H)
    (i : Fin m) : matrixTensorOperator A T x i = ∑ l, A i l • T (x l) := by
  simp [matrixTensorOperator]

theorem matrixTensorOperator_mul (A B : Matrix (Fin m) (Fin m) ℂ) (S T : E →L[ℂ] E) :
    matrixTensorOperator (A * B) (S * T) = matrixTensorOperator A S * matrixTensorOperator B T := by
  ext x i
  simp only [mul_apply_eq_comp, matrixTensorOperator_apply, Matrix.mul_apply,
    map_sum, map_smul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem matrixTensorOperator_one :
    matrixTensorOperator (1 : Matrix (Fin m) (Fin m) ℂ) (1 : E →L[ℂ] E) = 1 := by
  ext x i
  simp [matrixTensorOperator_apply, Matrix.one_apply]

theorem matrixTensorOperator_add (A B : Matrix (Fin m) (Fin m) ℂ) (T : E →L[ℂ] E) :
    matrixTensorOperator (A + B) T = matrixTensorOperator A T + matrixTensorOperator B T := by
  ext x i
  simp [matrixTensorOperator_apply, add_smul, Finset.sum_add_distrib]

theorem matrixTensorOperator_algebraMap (c : ℂ) (x : H) :
    matrixTensorOperator (algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) c) (1 : E →L[ℂ] E) x = c • x := by
  ext i
  simp [matrixTensorOperator_apply, Matrix.algebraMap_matrix_apply]

/-- A matrix unit moves one coordinate to another. -/
theorem matrixTensorOperator_single (a b : Fin m) (x : H) :
    matrixTensorOperator (Matrix.single a b (1 : ℂ)) (1 : E →L[ℂ] E) x =
      PiLp.single 2 a (x b) := by
  ext i
  rw [matrixTensorOperator_apply]
  by_cases hi : i = a
  · subst hi
    simp [Matrix.single, PiLp.single_eq_same]
  · simp [Matrix.single, hi, Ne.symm hi]

/-- Unitary matrices tensored with isometries preserve the Hilbert-sum inner product. -/
theorem inner_matrixTensorOperator {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin m) ℂ) {T : E →L[ℂ] E}
    (hT : ∀ v w : E, ⟪T v, T w⟫_ℂ = ⟪v, w⟫_ℂ) (x y : H) :
    ⟪matrixTensorOperator A T x, matrixTensorOperator A T y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hu (l j : Fin m) : ∑ i, starRingEnd ℂ (A i l) * A i j = if l = j then 1 else 0 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hA) l) j
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [matrixTensorOperator_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, hT]
  calc
    ∑ i, ∑ j, A i j * ∑ l, starRingEnd ℂ (A i l) * ⟪x l, y j⟫_ℂ
        = ∑ j, ∑ l, (∑ i, starRingEnd ℂ (A i l) * A i j) * ⟪x l, y j⟫_ℂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j, ⟪x j, y j⟫_ℂ := by
          simp only [hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]

variable {A K : Type*} [Group A] [Group K]

/-- The representation `(a, k) ↦ τ(k) ⊗ π(a)` of `A × K` on the Hilbert sum of
`m` copies of the space of `π`. -/
def matrixTensorRepresentation (π : A →* (E →L[ℂ] E)) (τ : K →* Matrix (Fin m) (Fin m) ℂ) :
    A × K →* (H →L[ℂ] H) where
  toFun p := matrixTensorOperator (τ p.2) (π p.1)
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one, map_one]
    exact matrixTensorOperator_one
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    exact matrixTensorOperator_mul _ _ _ _

theorem matrixTensorRepresentation_apply (π : A →* (E →L[ℂ] E))
    (τ : K →* Matrix (Fin m) (Fin m) ℂ) (p : A × K) (x : H) (i : Fin m) :
    matrixTensorRepresentation π τ p x i = ∑ l, τ p.2 i l • π p.1 (x l) :=
  matrixTensorOperator_apply _ _ _ _

/-- The tensor representation is unitary when both factors are. -/
theorem inner_matrixTensorRepresentation (π : A →* (E →L[ℂ] E))
    (τ : K →* Matrix (Fin m) (Fin m) ℂ)
    (hπ : ∀ (a : A) (v w : E), ⟪π a v, π a w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hτ : ∀ k, τ k ∈ Matrix.unitaryGroup (Fin m) ℂ) (p : A × K) (x y : H) :
    ⟪matrixTensorRepresentation π τ p x, matrixTensorRepresentation π τ p y⟫_ℂ = ⟪x, y⟫_ℂ :=
  inner_matrixTensorOperator (hτ p.2) (hπ p.1) x y

/-- Joint continuity of the tensor representation. -/
theorem isContinuousRepresentation_matrixTensor [TopologicalSpace A] [TopologicalSpace K]
    {π : A →* (E →L[ℂ] E)} {τ : K →* Matrix (Fin m) (Fin m) ℂ}
    (hπ : IsContinuousRepresentation π) (hτ : Continuous τ) :
    IsContinuousRepresentation (matrixTensorRepresentation π τ) := by
  unfold IsContinuousRepresentation at hπ ⊢
  have heq : (fun p : (A × K) × H => matrixTensorRepresentation π τ p.1 p.2) =
      fun p => WithLp.toLp 2 fun i => ∑ l, τ p.1.2 i l • π p.1.1 (p.2 l) := by
    funext p
    ext i
    exact matrixTensorRepresentation_apply π τ p.1 p.2 i
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine continuous_finsetSum _ fun l _ => Continuous.smul ?_ ?_
  · exact (continuous_apply l).comp ((continuous_apply i).comp
      (hτ.comp (continuous_snd.comp continuous_fst)))
  · exact hπ.comp ((continuous_fst.comp continuous_fst).prodMk
      ((PiLp.continuous_apply 2 _ l).comp continuous_snd))

/-- The tensor product of a topologically irreducible representation with an
irreducible matrix type of positive degree is topologically irreducible. -/
theorem isTopologicallyIrreducible_matrixTensor {π : A →* (E →L[ℂ] E)}
    {τ : K →* Matrix (Fin m) (Fin m) ℂ} (hm : 0 < m) (hπ : IsTopologicallyIrreducible π)
    (hτ : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ k, ∀ v ∈ W, τ k *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    IsTopologicallyIrreducible (matrixTensorRepresentation π τ) := by
  classical
  let i₀ : Fin m := ⟨0, hm⟩
  let _ : Nontrivial E := hπ.1
  refine ⟨?_, fun W hW hinv => ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨⟨PiLp.single 2 i₀ v, 0, fun h => hv ?_⟩⟩
    have := congrArg (fun x : H => x i₀) h
    simpa using this
  have hadj : Algebra.adjoin ℂ (Set.range fun k => τ k) = ⊤ :=
    (Plancherel.FiniteMatrixOpenness.matrix_irreducible_iff_adjoin_eq_top
      (fun k => τ k)).mp (fun U hU => hτ U hU)
  have hmat (B : Matrix (Fin m) (Fin m) ℂ) : ∀ x ∈ W, matrixTensorOperator B 1 x ∈ W := by
    have hB : B ∈ Algebra.adjoin ℂ (Set.range fun k => τ k) := hadj ▸ trivial
    induction hB using Algebra.adjoin_induction with
    | mem B hB =>
        obtain ⟨k, rfl⟩ := hB
        intro x hx
        have h := hinv (1, k) x hx
        change matrixTensorOperator (τ k) (π 1) x ∈ W at h
        rwa [map_one] at h
    | algebraMap c =>
        intro x hx
        rw [matrixTensorOperator_algebraMap]
        exact W.smul_mem c hx
    | add B C _ _ hB hC =>
        intro x hx
        rw [matrixTensorOperator_add, add_apply]
        exact W.add_mem (hB x hx) (hC x hx)
    | mul B C _ _ hB hC =>
        intro x hx
        rw [← one_mul (1 : E →L[ℂ] E), matrixTensorOperator_mul, mul_apply_eq_comp]
        exact hB _ (hC x hx)
  let ι : E →L[ℂ] H := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => E)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : Fin m => E) i₀
  have hι (v : E) : ι v = PiLp.single 2 i₀ v := rfl
  let T : Submodule ℂ E := W.comap ι.toLinearMap
  have hTclosed : IsClosed (T : Set E) := hW.preimage ι.continuous
  have hTinv (a : A) : ∀ v ∈ T, π a v ∈ T := by
    intro v hv
    have h := hinv (a, 1) (ι v) hv
    change matrixTensorOperator (τ 1) (π a) (ι v) ∈ W at h
    change ι (π a v) ∈ W
    convert h using 1
    ext i
    rw [hι, hι, matrixTensorOperator_apply, map_one]
    by_cases hi : i = i₀
    · subst hi
      simp [Matrix.one_apply]
    · simp [Matrix.one_apply, hi]
  rcases hπ.2 T hTclosed hTinv with hT | hT
  · left
    rw [Submodule.eq_bot_iff]
    intro x hx
    ext b
    have h := hmat (Matrix.single i₀ b 1) x hx
    rw [matrixTensorOperator_single, ← hι] at h
    have hb : x b ∈ T := h
    rw [hT, Submodule.mem_bot] at hb
    simp [hb]
  · right
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x = ∑ b, matrixTensorOperator (Matrix.single b i₀ 1) 1 (ι (x b)) := by
      ext i
      simp only [matrixTensorOperator_single, hι, PiLp.single_eq_same]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp [PiLp.single_apply]
    rw [hx]
    refine W.sum_mem fun b _ => hmat _ _ ?_
    have hb : x b ∈ T := hT ▸ Submodule.mem_top
    exact hb

/-- For a continuous unitary topologically irreducible representation `π` of `A` and a
continuous unitary irreducible matrix representation `τ` of `K` of positive degree, the
representation `(a, k) ↦ τ(k) ⊗ π(a)` of `A × K` on the Hilbert sum of `m` copies of the
space of `π` is continuous, unitary and topologically irreducible. -/
def MatrixTensorRepresentationStatement [TopologicalSpace A] [TopologicalSpace K]
    (π : A →* (E →L[ℂ] E)) (τ : K →* Matrix (Fin m) (Fin m) ℂ) : Prop :=
  IsContinuousRepresentation π → Continuous τ →
    (∀ (a : A) (v w : E), ⟪π a v, π a w⟫_ℂ = ⟪v, w⟫_ℂ) →
    (∀ k, τ k ∈ Matrix.unitaryGroup (Fin m) ℂ) →
    IsTopologicallyIrreducible π →
    (∀ W : Submodule ℂ (Fin m → ℂ), (∀ k, ∀ v ∈ W, τ k *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
    0 < m →
    IsContinuousRepresentation (matrixTensorRepresentation π τ) ∧
      (∀ (p : A × K) (x y : H),
        ⟪matrixTensorRepresentation π τ p x, matrixTensorRepresentation π τ p y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      IsTopologicallyIrreducible (matrixTensorRepresentation π τ)

theorem matrixTensorRepresentation_statement [TopologicalSpace A] [TopologicalSpace K]
    (π : A →* (E →L[ℂ] E)) (τ : K →* Matrix (Fin m) (Fin m) ℂ) :
    MatrixTensorRepresentationStatement π τ := fun hπ hτ hπu hτu hπi hτi hm =>
  ⟨isContinuousRepresentation_matrixTensor hπ hτ, inner_matrixTensorRepresentation π τ hπu hτu,
    isTopologicallyIrreducible_matrixTensor hm hπi hτi⟩

section Finite

variable {A K : Type*} [Group A] [Group K] {Kc A₀ : Type*} [Group Kc] [Group A₀]

/-- A vector of the tensor representation, restricted along `ψ : Kc → A × K`, is
`Kc`-finite exactly when its coordinates are finite for the restriction of `π` along
`ι : A₀ → A`, provided the first component of `ψ` lies in the image of `ι` and `ψ ∘ φ`
is `(ι, 1)`. -/
theorem isFiniteVector_matrixTensor_iff {π : A →* (E →L[ℂ] E)}
    {τ : K →* Matrix (Fin m) (Fin m) ℂ} (ρ : Representation ℂ Kc H)
    (σ : Representation ℂ A₀ E) (ψ : Kc →* A × K) (ι : A₀ →* A) (φ : A₀ →* Kc)
    (hρ : ∀ k x, ρ k x = matrixTensorRepresentation π τ (ψ k) x)
    (hσ : ∀ a v, σ a v = π (ι a) v)
    (hψ : ∀ k, ∃ a, (ψ k).1 = ι a) (hφ : ∀ a, ψ (φ a) = (ι a, 1)) (x : H) :
    FiniteVectors.IsFiniteVector ρ x ↔ ∀ i, FiniteVectors.IsFiniteVector σ (x i) := by
  classical
  constructor
  · intro hx i
    have : Module.Finite ℂ (FiniteVectors.orbitSpan ρ x) := hx
    let p : H →ₗ[ℂ] E := (PiLp.proj 2 (fun _ : Fin m => E) i : H →L[ℂ] E).toLinearMap
    have hle : FiniteVectors.orbitSpan σ (x i) ≤ (FiniteVectors.orbitSpan ρ x).map p := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      refine ⟨ρ (φ a) x, FiniteVectors.action_mem_orbitSpan ρ (φ a) x, ?_⟩
      simp only [p, ContinuousLinearMap.coe_coe, PiLp.proj_apply, hρ, hσ, hφ,
        matrixTensorRepresentation_apply, map_one, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Submodule.finiteDimensional_of_le hle
  · intro hx
    let F : Submodule ℂ E := ⨆ l, FiniteVectors.orbitSpan σ (x l)
    have hF : Module.Finite ℂ F := by
      have (l : Fin m) : Module.Finite ℂ (FiniteVectors.orbitSpan σ (x l)) := hx l
      infer_instance
    have hFinv (a : A₀) : ∀ v ∈ F, π (ι a) v ∈ F := by
      intro v hv
      rw [← hσ]
      refine Submodule.iSup_induction _ (motive := fun v => σ a v ∈ F) hv ?_ ?_ ?_
      · intro l w hw
        exact Submodule.mem_iSup_of_mem l
          ((FiniteVectors.orbitSubrepresentation σ (x l)).apply_mem_toSubmodule a hw)
      · simp
      · intro v w hv hw
        rw [map_add]
        exact F.add_mem hv hw
    let S : Subrepresentation ρ :=
      { toSubmodule := ⨅ i, F.comap (PiLp.proj 2 (fun _ : Fin m => E) i : H →L[ℂ] E).toLinearMap
        apply_mem_toSubmodule := by
          intro k y hy
          simp only [Submodule.mem_iInf, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
            PiLp.proj_apply] at hy ⊢
          intro i
          obtain ⟨a, ha⟩ := hψ k
          rw [hρ, matrixTensorRepresentation_apply, ha]
          exact F.sum_mem fun l _ => F.smul_mem _ (hFinv a _ (hy l)) }
    have hS : Module.Finite ℂ S.toSubmodule := by
      let f : S.toSubmodule →ₗ[ℂ] (Fin m → F) :=
        { toFun := fun y i => ⟨(y : H) i, by
            have hy := y.property
            change (y : H) ∈ ⨅ i, F.comap _ at hy
            simp only [Submodule.mem_iInf, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
              PiLp.proj_apply] at hy
            exact hy i⟩
          map_add' := fun y z => by
            funext i
            exact Subtype.ext rfl
          map_smul' := fun c y => by
            funext i
            exact Subtype.ext rfl }
      refine Module.Finite.of_injective f fun y z hyz => Subtype.ext ?_
      ext i
      exact congrArg Subtype.val (congrFun hyz i)
    apply FiniteVectors.isFiniteVector_of_mem ρ S
    change x ∈ ⨅ i, F.comap _
    simp only [Submodule.mem_iInf, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      PiLp.proj_apply]
    intro i
    exact Submodule.mem_iSup_of_mem i (FiniteVectors.self_mem_orbitSpan σ (x i))

end Finite

section Admissible

/-- Admissibility passes back along finitely many coordinate maps which are jointly
injective and intertwine a restriction along a continuous homomorphism with an
admissible representation. -/
theorem isAdmissibleGKModule_of_coordinates {K K₁ V W : Type*} [Group K] [TopologicalSpace K]
    [Group K₁] [TopologicalSpace K₁] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ K V} {σ : Representation ℂ K₁ W} (φ : K₁ →* K) (hφ : Continuous φ)
    {ι : Type*} [Fintype ι] (p : ι → V →ₗ[ℂ] W)
    (hp : ∀ i (k : K₁) v, p i (ρ (φ k) v) = σ k (p i v))
    (hinj : ∀ v, (∀ i, p i v = 0) → v = 0)
    (hσ : IsAdmissibleGKModule σ) : IsAdmissibleGKModule ρ := by
  intro d τ hτ
  have hfin : FiniteDimensional ℂ (gkIntertwiners σ d (τ.comp φ)) := hσ d (τ.comp φ) (hτ.comp hφ)
  let F : gkIntertwiners ρ d τ →ₗ[ℂ] (ι → gkIntertwiners σ d (τ.comp φ)) :=
    { toFun := fun T i => ⟨(p i).comp T.val, fun k x => by
          simp only [LinearMap.comp_apply, MonoidHom.comp_apply]
          rw [T.property (φ k) x, hp]⟩
      map_add' := fun T T' => by
        funext i
        apply Subtype.ext
        simp [LinearMap.comp_add]
      map_smul' := fun c T => by
        funext i
        apply Subtype.ext
        simp [LinearMap.comp_smul] }
  refine Module.Finite.of_injective F fun T T' hTT' => Subtype.ext (LinearMap.ext fun x => ?_)
  have h (i : ι) : p i (T.val x) = p i (T'.val x) :=
    congrArg (fun S : gkIntertwiners σ d (τ.comp φ) => S.val x) (congrFun hTT' i)
  have := hinj (T.val x - T'.val x) fun i => by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp this

end Admissible

end Langlands.Archimedean
