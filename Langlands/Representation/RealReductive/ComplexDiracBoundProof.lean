import Langlands.Representation.RealReductive.ComplexDiracBoundStatement
import Langlands.Representation.RealReductive.DiracGLBound

/-!
# Proof of the Dirac inequality for `GL_n(ℂ)` on lowest `U(n)`-types

The representation `ρ` of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` gives the representation
`π(X) = ρ(X, X̄)` of the real Lie algebra `𝔤𝔩_n(ℂ)` by skew-Hermitian operators and the
representation `κ(Z) = ρ(Z, -Zᵀ)` of the complex Lie algebra `𝔤𝔩_n(ℂ)`, which agree on
`𝔲(n)`. With `L(Z) = ρ(Z, 0)` and `R(Z) = ρ(0, Zᵀ)` one has `π(H) = L(H) + R(H)` for Hermitian
`H` and `π(Y) = L(Y) - R(Y)` for skew-Hermitian `Y`, so the Casimir element
`Ω_𝔤 = ∑_a π(x_a)² - ∑_i π(y_i)²` of `B = Re tr` is
`∑_{p,q} ((L + R)(E_pq)(L + R)(E_qp) + (L - R)(E_pq)(L - R)(E_qp)) = 2 (C_false + C_true)`.
The theorem `DiracGL.dirac_bound` then gives the inequality.
-/

noncomputable section

namespace Langlands.RealReductive.DiracGL

open Matrix Langlands.RealReductive.Dirac Langlands.Shimura Langlands.Shimura.ClozelRealPlace

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- `Z ↦ (Z, -Zᵀ)` as a homomorphism of complex Lie algebras. -/
def compactLie (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool where
  toFun := compactPair
  map_add' Z W := by
    refine HarrisUnitaryLieAlgebra.ext (funext fun b => ?_)
    cases b <;> simp [compactPair, transpose_add, add_comm]
  map_smul' c Z := by
    refine HarrisUnitaryLieAlgebra.ext (funext fun b => ?_)
    cases b <;> simp [compactPair, transpose_smul]
  map_lie' {Z W} := by
    refine HarrisUnitaryLieAlgebra.ext (funext fun b => ?_)
    cases b
    · simp [compactPair, Ring.lie_def]
    · simp [compactPair, Ring.lie_def, transpose_sub, transpose_mul]

/-- The factor maps `L(Z) = ρ(Z, 0)` and `R(Z) = ρ(0, Zᵀ)`. -/
def factorL {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ V) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ V where
  toFun X := ρ (HarrisUnitaryLieAlgebra.mk (Pi.single false X))
  map_add' X Y := by
    rw [← map_add]
    congr 1
    exact HarrisUnitaryLieAlgebra.ext (by simp [Pi.single_add])
  map_smul' c X := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    exact HarrisUnitaryLieAlgebra.ext (by simp [Pi.single_smul'])

def factorR {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ V) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ V where
  toFun X := ρ (HarrisUnitaryLieAlgebra.mk (Pi.single true X.transpose))
  map_add' X Y := by
    rw [← map_add]
    congr 1
    exact HarrisUnitaryLieAlgebra.ext (by simp [Pi.single_add, transpose_add])
  map_smul' c X := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    exact HarrisUnitaryLieAlgebra.ext (by simp [Pi.single_smul', transpose_smul])

theorem map_conj_of_herm {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H) :
    H.map (starRingEnd ℂ) = Hᵀ := by
  ext i j
  have h := congrFun (congrFun hH j) i
  simp only [conjTranspose_apply] at h
  simp only [map_apply, transpose_apply]
  exact h

theorem map_conj_of_skew {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Yᴴ = -Y) :
    Y.map (starRingEnd ℂ) = -Yᵀ := by
  ext i j
  have h := congrFun (congrFun hY j) i
  simp only [conjTranspose_apply] at h
  simp only [map_apply]
  exact h

section Rep

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ V)

theorem complexification_herm {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H) :
    ρ (complexification (fun _ : Unit => H)) = factorL ρ H + factorR ρ H := by
  rw [factorL, factorR, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    ← map_add]
  congr 1
  refine HarrisUnitaryLieAlgebra.ext (funext fun b => ?_)
  cases b <;> simp [complexification, map_conj_of_herm hH]

theorem complexification_skew {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Yᴴ = -Y) :
    ρ (complexification (fun _ : Unit => Y)) = factorL ρ Y - factorR ρ Y := by
  rw [factorL, factorR, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    ← map_sub]
  congr 1
  refine HarrisUnitaryLieAlgebra.ext (funext fun b => ?_)
  cases b <;> simp [complexification, map_conj_of_skew hY]

theorem compactPair_eq_complexification {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Yᴴ = -Y) :
    compactPair Y = complexification (fun _ : Unit => Y) := by
  refine HarrisUnitaryLieAlgebra.ext (funext fun b => ?_)
  cases b <;> simp [compactPair, complexification, map_conj_of_skew hY]

/-- `(a + b)(c + d) + (a - b)(c - d) = 2 (ac + bd)` in a ring. -/
theorem add_mul_add_add_sub_mul_sub {A : Type*} [Ring A] (a b c d : A) :
    (a + b) * (c + d) + (a - b) * (c - d) = 2 * (a * c) + 2 * (b * d) := by
  simp only [add_mul, mul_add, sub_mul, mul_sub, two_mul]
  abel

end Rep

section Casimir

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The Casimir element of `B = Re tr` acts by `2 (C_false + C_true)`. -/
theorem casimirOperator_eq :
    casimirOperator (fun X => ρ (complexification (fun _ : Unit => X))) pFrameFin kFrameFin =
      (2 : ℂ) • (factorCasimir ρ false + factorCasimir ρ true) := by
  have hp : ∑ a : Fin (n * n), ρ (complexification (fun _ : Unit => pFrameFin a)) *
      ρ (complexification (fun _ : Unit => pFrameFin a)) =
      ∑ p, ∑ q, (factorL ρ + factorR ρ) (single p q 1) * (factorL ρ + factorR ρ) (single q p 1) := by
    rw [← sum_pFrameFin_sq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hs : (pFrameFin (n := n) a)ᴴ = pFrameFin a := pFrame_conjTranspose _
    rw [complexification_herm ρ hs, LinearMap.add_apply]
  have hk : ∑ a : Fin (n * n), ρ (complexification (fun _ : Unit => kFrameFin a)) *
      ρ (complexification (fun _ : Unit => kFrameFin a)) =
      -∑ p, ∑ q, (factorL ρ - factorR ρ) (single p q 1) * (factorL ρ - factorR ρ) (single q p 1) := by
    rw [← sum_kFrameFin_sq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hs : (kFrameFin (n := n) a)ᴴ = -kFrameFin a := kFrame_conjTranspose _
    rw [complexification_skew ρ hs, LinearMap.sub_apply]
  have hR : ∑ p : Fin n, ∑ q : Fin n, factorR ρ (single p q 1) * factorR ρ (single q p 1) =
      factorCasimir ρ true := by
    rw [factorCasimir, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [factorR, LinearMap.coe_mk, AddHom.coe_mk, transpose_single]
  have hL : ∑ p : Fin n, ∑ q : Fin n, factorL ρ (single p q 1) * factorL ρ (single q p 1) =
      factorCasimir ρ false := rfl
  unfold casimirOperator
  rw [hp, hk, sub_neg_eq_add, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, LinearMap.add_apply, LinearMap.sub_apply,
    add_mul_add_add_sub_mul_sub]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hL, hR, two_smul, two_mul, two_mul]
  abel

end Casimir

end Langlands.RealReductive.DiracGL

namespace Langlands.RealReductive

open Matrix Langlands.RealReductive.Dirac Langlands.RealReductive.DiracGL
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The Dirac inequality for `GL_n(ℂ)` on highest weight vectors of `U(n)`-types.** -/
theorem complexDiracBound.{u} : ComplexDiracBoundStatement.{u} := by
  intro n V _ _ ρ hskew c₀ c₁ h₀ h₁ W hWfin hW η v hvW hv τ hτ
  have := hWfin
  set π : Matrix (Fin n) (Fin n) ℂ → Module.End ℂ V :=
    fun X => ρ (complexification (fun _ : Unit => X)) with hπdef
  have hπ : IsSkewRepresentation π := by
    refine ⟨fun X Y => ?_, fun r X => ?_, fun X Y => ?_, fun X v w => hskew _ v w⟩
    · rw [hπdef]
      simp only
      rw [← map_add]
      congr 1
      refine HarrisUnitaryLieAlgebra.ext (funext fun b => ?_)
      cases b <;> simp [complexification, Matrix.map_add]
    · rw [hπdef]
      simp only
      rw [← map_smul]
      congr 1
      refine HarrisUnitaryLieAlgebra.ext (funext fun b => ?_)
      rw [HarrisUnitaryLieAlgebra.matrices_smul]
      ext i j
      cases b <;> simp [complexification, Complex.real_smul]
    · rw [hπdef]
      simp only
      rw [← Ring.lie_def, ← LieHom.map_lie]
      congr 1
      refine HarrisUnitaryLieAlgebra.ext (funext fun b => ?_)
      cases b
      · simp [complexification, Ring.lie_def]
      · simp [complexification, Ring.lie_def, Matrix.map_sub, Matrix.map_mul]
  have hκ : ∀ Y : Matrix (Fin n) (Fin n) ℂ, Yᴴ = -Y → (ρ.comp (compactLie n)) Y = π Y := by
    intro Y hY
    change ρ (compactPair Y) = ρ (complexification (fun _ : Unit => Y))
    rw [compactPair_eq_complexification hY]
  have hc : casimirOperator π pFrameFin kFrameFin = ((2 * (c₀ + c₁) : ℝ) : ℂ) • 1 := by
    rw [hπdef, casimirOperator_eq, h₀, h₁, ← add_smul, smul_smul]
    push_cast
    rfl
  exact dirac_bound π hπ (ρ.comp (compactLie n)) hκ (2 * (c₀ + c₁)) hc W (fun Z w hw => hW Z w hw)
    η hvW hv τ hτ

end Langlands.RealReductive
