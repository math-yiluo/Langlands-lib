import Langlands.Group.GL.BlockIwahoriDefinitions
import Langlands.BaseChange.CyclicInductionMultiplicationDiscriminant
import Langlands.ClassFieldTheory.Local.Norms

/-! # Levi coordinates for a product of scalar actions -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear (BlockShape determinant)
open LocalClassField (normUnits)
open Matrix Module

variable {K : Type*} [Field K] {r : ℕ}

private theorem realize_block_coordinates (B : BlockShape r)
    (q : ∀ i, (Fin r → K) →ₗ[K] (Fin (B.size i) → K))
    (hq : ∀ v w, (∀ i, q i v = q i w) → v = w) :
    ∃ a : GeneralLinear r K, ∀ v i j, (a.val *ᵥ v) (B.index i j) = q i v j := by
  let p : (Fin r → K) →ₗ[K] (Fin r → K) := LinearMap.pi fun k =>
    (LinearMap.proj (B.indexEquiv.symm k).2).comp (q (B.indexEquiv.symm k).1)
  have hp (v i j) : p v (B.index i j) = q i v j := by
    change q (B.indexEquiv.symm (B.indexEquiv ⟨i, j⟩)).1 v
      (B.indexEquiv.symm (B.indexEquiv ⟨i, j⟩)).2 = _
    rw [Equiv.symm_apply_apply]
  have hi : Function.Injective p := by
    intro v w h
    apply hq
    intro i
    funext j
    rw [← hp, ← hp, h]
  let E := LinearEquiv.ofInjectiveEndo p hi
  let a : GeneralLinear r K := Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv E)
  refine ⟨a, fun v i j => ?_⟩
  change (LinearMap.toMatrix' p).toLin' v (B.index i j) = _
  rw [Matrix.toLin'_toMatrix', hp]

private theorem levi_mulVec (B : BlockShape r) (z : B.Levi K)
    (w : Fin r → K) (i : Fin B.length) (j : Fin (B.size i)) :
    ((B.leviEmbedding K z).val *ᵥ w) (B.index i j) =
      ((z i).val *ᵥ (fun l => w (B.index i l))) j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp B.indexEquiv, Fintype.sum_sigma, Fintype.sum_eq_single i]
  · exact Finset.sum_congr rfl fun l _ => congrArg (· * w (B.index i l))
      (B.leviEmbedding_apply_same K z i j l)
  · intro k hk
    exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left
      (B.leviEmbedding_apply_ne K z j l hk.symm) _

private theorem block_conjugate (B : BlockShape r) (a T Z : GeneralLinear r K)
    (h : ∀ v i j, (a.val *ᵥ T.val *ᵥ v) (B.index i j) =
      (Z.val *ᵥ a.val *ᵥ v) (B.index i j)) : a * T * a⁻¹ = Z := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Matrix.ext_iff_mulVec]
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := B.indexEquiv.surjective k
  exact h v i j

/-- The extension-field coordinates of a scalar action form Levi blocks. Scaling one
coordinate by a base-field unit gives the corresponding block scalar in the same basis. -/
def ScalarCoordinateLevi (K : Type*) [Field K] (ι : Type*) [Fintype ι] (L : ι → Type*)
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)]
    (d : ι → ℕ) (r : ℕ) : Prop :=
  ∀ (T : GeneralLinear r K) (x : ∀ i, (L i)ˣ)
    (e : (Fin r → K) ≃ₗ[K] ∀ i, Fin (d i) → L i),
    (∀ v i, e (T.val *ᵥ v) i = (x i : L i) • e v i) →
    ∃ (B : BlockShape r) (z : B.Levi K) (a : GeneralLinear r K),
      a * T * a⁻¹ = B.leviEmbedding K z ∧
      ∀ i (k : Fin (d i)), ∃ j : Fin B.length,
        determinant (z j) = normUnits K (L i) (x i) ∧
        ∀ (u : Kˣ) (U : GeneralLinear r K),
          (∀ v, e (U.val *ᵥ v) i k = (u : K) • e v i k) →
          (∀ v b (l : Fin (d b)), (⟨b, l⟩ : Σ t, Fin (d t)) ≠ ⟨i, k⟩ →
            e (U.val *ᵥ v) b l = e v b l) →
          a * U * a⁻¹ = B.blockScalar K (Pi.mulSingle j u)

variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)] {d : ι → ℕ}

set_option maxHeartbeats 600000 in
theorem scalarCoordinateLevi : ScalarCoordinateLevi K ι L d r := by
  classical
  intro T x e he
  let S := Σ i, Fin (d i)
  let t : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let B : BlockShape r := {
    length := Fintype.card S
    size := fun j => finrank K (L (t j).1)
    positive := fun _ => Module.finrank_pos
    sum_eq := by
      rw [Equiv.sum_comp t (fun s : S => finrank K (L s.1)), Fintype.sum_sigma]
      have h := e.finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_pi_fintype] at h
      simp_rw [Module.finrank_pi_fintype] at h
      exact h.symm }
  let b (j : Fin B.length) : Basis (Fin (B.size j)) K (L (t j).1) := Module.finBasis K _
  let q (j : Fin B.length) : (Fin r → K) →ₗ[K] (Fin (B.size j) → K) :=
    (b j).equivFun.toLinearMap.comp ((LinearMap.proj (t j).2).comp
      ((LinearMap.proj (t j).1).comp e.toLinearMap))
  have hq (v w) (h : ∀ j, q j v = q j w) : v = w := by
    apply e.injective
    funext i k
    suffices ∀ s : S, e v s.1 s.2 = e w s.1 s.2 from this ⟨i, k⟩
    intro s
    obtain ⟨j, rfl⟩ := t.surjective s
    exact (b j).equivFun.injective (h j)
  obtain ⟨a, ha⟩ := realize_block_coordinates B q hq
  change ∀ v i j, (a.val *ᵥ v) (B.index i j) = (b i).equivFun (e v (t i).1 (t i).2) j at ha
  let z : B.Levi K := fun j => multiplicationMatrix (b j) (x (t j).1)
  refine ⟨B, z, a, ?_, ?_⟩
  · apply block_conjugate B
    intro v i j
    rw [ha, he, Pi.smul_apply, smul_eq_mul, levi_mulVec]
    simp_rw [ha]
    exact congrFun (Algebra.leftMulMatrix_mulVec_repr (b i) (x (t i).1 : L (t i).1)
      (e v (t i).1 (t i).2)) j |>.symm
  · suffices ∀ s : S, ∃ j : Fin B.length,
        determinant (z j) = normUnits K (L s.1) (x s.1) ∧
        ∀ (u : Kˣ) (U : GeneralLinear r K),
          (∀ v, e (U.val *ᵥ v) s.1 s.2 = (u : K) • e v s.1 s.2) →
          (∀ v b (l : Fin (d b)), (⟨b, l⟩ : Σ t, Fin (d t)) ≠ s →
            e (U.val *ᵥ v) b l = e v b l) →
          a * U * a⁻¹ = B.blockScalar K (Pi.mulSingle j u) from fun i k => this ⟨i, k⟩
    intro s
    obtain ⟨j, rfl⟩ := t.surjective s
    refine ⟨j, Units.ext (Algebra.norm_eq_matrix_det (b j) (x (t j).1 : L (t j).1)).symm, ?_⟩
    intro u U hu hother
    apply block_conjugate B
    intro v i l
    rw [ha, B.coe_blockScalar, Matrix.mulVec_diagonal, ha]
    have hi : (B.indexEquiv.symm (B.index i l)).1 = i := by
      change (B.indexEquiv.symm (B.indexEquiv ⟨i, l⟩)).1 = i
      rw [Equiv.symm_apply_apply]
    rw [hi]
    by_cases hij : i = j
    · subst i
      rw [hu, map_smul, Pi.smul_apply, smul_eq_mul, Pi.mulSingle_eq_same]
    · rw [hother v (t i).1 (t i).2 (t.injective.ne hij), Pi.mulSingle_eq_of_ne hij, Units.val_one, one_mul]

end Langlands.BaseChange
