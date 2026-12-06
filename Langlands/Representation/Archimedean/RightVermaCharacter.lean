import Langlands.Representation.Archimedean.LowerVermaShiftedCharacter
import Langlands.Representation.Archimedean.ComplexGenericLargeReduction

/-!
# Right highest-weight functionals and lower Verma characters

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean.VermaShifted

open VermaGL InfinitesimalCharacter
open scoped Matrix
open ComplexGenericLarge (conjLieB conjLieB_apply conjLieB_one ConjFixesCenter
  conjFixesCenter_mul conjFixesCenter_idempotent)

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ)

local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- Transposition, as a Lie homomorphism into the opposite of `U(𝔤𝔩_n(ℂ))`. -/
def transposeLie : M →ₗ⁅ℂ⁆ (glU n)ᵐᵒᵖ := BGChase.trLie

/-- The anti-automorphism of `U(𝔤𝔩_n(ℂ))` induced by transposition. -/
def transposeU (u : glU n) : glU n :=
  BGChase.trU u

theorem transposeU_ι (X : M) :
    transposeU n (UniversalEnvelopingAlgebra.ι ℂ X) = UniversalEnvelopingAlgebra.ι ℂ Xᵀ := by
  exact BGChase.trU_ι X

theorem transposeU_unitU (p q : Fin n) : transposeU n (unitU n p q) = unitU n q p := by
  rw [unitU, transposeU_ι, Matrix.transpose_single]

theorem transposeU_mul (u v : glU n) :
    transposeU n (u * v) = transposeU n v * transposeU n u := by
  exact BGChase.trU_mul u v

theorem transposeU_one : transposeU n 1 = 1 := by
  exact BGChase.trU_one

theorem transposeU_algebraMap (c : ℂ) :
    transposeU n (algebraMap ℂ (glU n) c) = algebraMap ℂ (glU n) c := by
  exact BGChase.trU_algebraMap c

theorem transposeU_add (u v : glU n) :
    transposeU n (u + v) = transposeU n u + transposeU n v := by
  exact map_add BGChase.trU u v

theorem transposeU_smul (c : ℂ) (u : glU n) :
    transposeU n (c • u) = c • transposeU n u := by
  exact map_smul BGChase.trU c u

theorem transposeU_transposeU (u : glU n) : transposeU n (transposeU n u) = u :=
  BGChase.trU_trU u

theorem transposeU_mem_center {z : glU n} (hz : z ∈ center n) : transposeU n z ∈ center n := by
  exact BGChase.trU_mem_center hz

/-- Transposition restricted to the centre of `U(𝔤𝔩_n(ℂ))`. -/
def transposeCenter (z : center n) : center n :=
  SphericalKernel.trC z

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The action on linear functionals by precomposition with the transposed element. -/
def rightDualAction (A : glU n →ₐ[ℂ] Module.End ℂ V) :
    glU n →ₐ[ℂ] Module.End ℂ (Module.Dual ℂ V) where
  toFun u := (A (transposeU n u)).dualMap
  map_one' := by
    rw [transposeU_one, map_one]
    rfl
  map_mul' u v := by
    rw [transposeU_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.dualMap_comp_dualMap]
  map_zero' := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    simp [transposeU]
  map_add' u v := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    simp [transposeU_add]
  commutes' c := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    simp [transposeU_algebraMap, Module.algebraMap_end_apply]

theorem rightDualAction_apply (A : glU n →ₐ[ℂ] Module.End ℂ V) (u : glU n)
    (ℓ : Module.Dual ℂ V) : rightDualAction n A u ℓ = ℓ ∘ₗ A (transposeU n u) :=
  rfl

/-- A functional killed on the right by the strictly upper triangular matrix units and of right
diagonal weight `lam` transforms under the centre by the lower Verma character of `lam`,
evaluated after transposition. -/
theorem rightCharacter_action (lam : Fin n → ℂ) (A : glU n →ₐ[ℂ] Module.End ℂ V)
    (ℓ : Module.Dual ℂ V) (hu : ∀ p q : Fin n, p < q → ℓ ∘ₗ A (unitU n p q) = 0)
    (hd : ∀ p : Fin n, ℓ ∘ₗ A (unitU n p p) = lam p • ℓ) (z : center n) :
    ℓ ∘ₗ A z = character n lam (transposeCenter n z) • ℓ := by
  have h := character_action n lam (rightDualAction n A) ℓ
    (fun p q hqp => by rw [rightDualAction_apply, transposeU_unitU]; exact hu q p hqp)
    (fun p => by rw [rightDualAction_apply, transposeU_unitU]; exact hd p)
    (transposeCenter n z)
  rw [rightDualAction_apply] at h
  change ℓ ∘ₗ A (transposeU n (transposeU n z)) = _ at h
  rwa [transposeU_transposeU] at h

/-! ## Reordering the coordinates -/

/-- The permutation matrix of `π`, as a unit, so that conjugation sends `E_pq` to
`E_{π p, π q}`. -/
def permUnit (π : Equiv.Perm (Fin n)) : Mˣ where
  val := Equiv.Perm.permMatrix ℂ π⁻¹
  inv := Equiv.Perm.permMatrix ℂ π
  val_inv := by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  inv_val := by
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

theorem conjLieB_permUnit_single (π : Equiv.Perm (Fin n)) (p q : Fin n) :
    conjLieB (permUnit n π) (Matrix.single p q 1) = Matrix.single (π p) (π q) 1 := by
  rw [conjLieB_apply]
  change Equiv.Perm.permMatrix ℂ π⁻¹ * Matrix.single p q 1 * Equiv.Perm.permMatrix ℂ π = _
  unfold Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.single_apply, Equiv.Perm.inv_def, id]
  by_cases hi : π.symm i = p
  · by_cases hj : π.symm j = q
    · subst hi hj
      simp
    · have hj' : ¬ π q = j := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
      rw [ite_eq_right (fun h => hj h.2.symm), ite_eq_right (fun h => hj' h.2)]
  · have hi' : ¬ π p = i := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    rw [ite_eq_right (fun h => hi h.1.symm), ite_eq_right (fun h => hi' h.1)]

private theorem conjFixesCenter_permMatrix (π : Equiv.Perm (Fin n)) :
    ConjFixesCenter (Equiv.Perm.permMatrix ℂ π : M) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    intro w hw z _
    have : w = 1 := Units.ext (by rw [hw, Matrix.permMatrix_one, Units.val_one])
    rw [this, conjLieB_one, envMap_id, AlgHom.id_apply]
  | swap_mul f x y _ hf =>
    rw [Matrix.permMatrix_mul]
    have hP : (Equiv.swap x y).permMatrix ℂ * (Equiv.swap x y).permMatrix ℂ = (1 : M) := by
      rw [← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]
    let e : M := (1 / 2 : ℂ) • (1 - (Equiv.swap x y).permMatrix ℂ)
    have he : e * e = e := by
      dsimp only [e]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub, mul_sub, hP]
      simp only [one_mul, mul_one]
      module
    have hs : ((Equiv.swap x y).permMatrix ℂ : M) = 1 + ((-1 : ℂ) - 1) • e := by
      dsimp only [e]
      module
    have hunit : IsUnit (f.permMatrix ℂ : M) := by
      refine ⟨⟨Equiv.Perm.permMatrix ℂ f, Equiv.Perm.permMatrix ℂ f⁻¹, ?_, ?_⟩, rfl⟩
      · rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
      · rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
    refine conjFixesCenter_mul hunit hf ?_
    rw [hs]
    exact conjFixesCenter_idempotent he (by norm_num)

theorem envMap_conjLieB_permUnit (π : Equiv.Perm (Fin n)) (z : center n) :
    envMap (conjLieB (permUnit n π)) z = z :=
  conjFixesCenter_permMatrix n π⁻¹ (permUnit n π) rfl z z.property

/-- The reordered form of `rightCharacter_action`: the functional is killed on the right by
the matrix units `E_{π p, π q}` with `p < q`. -/
theorem rightCharacter_action_perm (π : Equiv.Perm (Fin n)) (lam : Fin n → ℂ)
    (A : glU n →ₐ[ℂ] Module.End ℂ V) (ℓ : Module.Dual ℂ V)
    (hu : ∀ p q : Fin n, p < q → ℓ ∘ₗ A (unitU n (π p) (π q)) = 0)
    (hd : ∀ p : Fin n, ℓ ∘ₗ A (unitU n (π p) (π p)) = lam p • ℓ) (z : center n) :
    ℓ ∘ₗ A z = character n lam (transposeCenter n z) • ℓ := by
  let A' := A.comp (envMap (conjLieB (permUnit n π)))
  have hA' (p q : Fin n) : A' (unitU n p q) = A (unitU n (π p) (π q)) := by
    change A (envMap (conjLieB (permUnit n π)) (UniversalEnvelopingAlgebra.ι ℂ _)) = _
    rw [envMap_ι, conjLieB_permUnit_single]
  have h := rightCharacter_action n lam A' ℓ (fun p q hpq => by rw [hA']; exact hu p q hpq)
    (fun p => by rw [hA']; exact hd p) z
  change ℓ ∘ₗ A (envMap (conjLieB (permUnit n π)) z) = _ at h
  rwa [envMap_conjLieB_permUnit] at h

/-- If the centre acts by a scalar, the scalar is the transposed lower Verma character of the
right weight of any nonzero right highest-weight functional. -/
theorem eq_rightCharacter_of_smul_one (π : Equiv.Perm (Fin n)) (lam : Fin n → ℂ)
    (A : glU n →ₐ[ℂ] Module.End ℂ V) (ℓ : Module.Dual ℂ V) (hℓ : ℓ ≠ 0)
    (hu : ∀ p q : Fin n, p < q → ℓ ∘ₗ A (unitU n (π p) (π q)) = 0)
    (hd : ∀ p : Fin n, ℓ ∘ₗ A (unitU n (π p) (π p)) = lam p • ℓ) (z : center n) {c : ℂ}
    (hc : A z = c • 1) : c = character n lam (transposeCenter n z) := by
  have h := rightCharacter_action_perm n π lam A ℓ hu hd z
  rw [hc, LinearMap.comp_smul, Module.End.one_eq_id, LinearMap.comp_id] at h
  exact smul_left_injective ℂ hℓ h

end Langlands.Archimedean.VermaShifted
