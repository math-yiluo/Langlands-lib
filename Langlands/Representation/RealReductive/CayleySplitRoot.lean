import Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityStatement
import Langlands.Representation.RealReductive.CartanRegularFactors

/-! # The real root in a Cayley-transformed Cartan -/

set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : RealReductiveGroup A G}
    {h h' : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
    {T : h} {U V : R.lieAlgebra}

/-- The eigenline through `T - U` detects the new real root and its character at
the common element. The root reads off the coefficient of `V`. -/
theorem exists_cayley_split_root (hh : R.IsThetaStableCartan h)
    (hh' : R.IsThetaStableCartan h') (hT : (α T).im = 1)
    (hplane : R.IsNoncompactCartanRootPlane α U V) (hbr : ⁅U, V⁆ = (T : R.lieAlgebra))
    (hc : ∀ X : R.lieAlgebra, X ∈ h' ↔
      ∃ Z : h, α Z = 0 ∧ ∃ b : ℝ, X = (Z : R.lieAlgebra) + b • V)
    (s : R.cartanSubgroup h') (hs : (s : R.zeroGroup) ∈ R.cartanSubgroup h) :
    R.adjoint ((s : R.zeroGroup) : G) U = U ∧
    ∃ β : h' →ₗ[ℝ] ℂ, R.IsRealCartanRoot h' β ∧ (R.cartanRootCharacter h' β s : ℂ) = 1 ∧
      ∀ (X : h') (Z : h), α Z = 0 → ∀ b : ℝ,
        (X : R.lieAlgebra) = (Z : R.lieAlgebra) + b • V → β X = b := by
  let X := (T : R.lieAlgebra) - U
  let g : G := (s : R.zeroGroup)
  have htu : ⁅(T : R.lieAlgebra), U⁆ = -V := by simpa [hT] using (hplane.2.2.2.1 T).1
  have htv : ⁅(T : R.lieAlgebra), V⁆ = U := by simpa [hT] using (hplane.2.2.2.1 T).2
  have hv : V ∈ h' := (hc _).mpr ⟨0, map_zero _, 1, by simp⟩
  have hst : R.adjoint g T = T := R.mem_cartanSubgroup.mp hs _ T.property
  have hsv : R.adjoint g V = V := R.mem_cartanSubgroup.mp s.property _ hv
  have hsu : R.adjoint g U = U := by rw [← htv, R.adjoint_lie, hst, hsv]
  refine ⟨hsu, ?_⟩
  have hX : X ≠ 0 := by
    intro he
    have ht : ⁅(T : R.lieAlgebra), X⁆ = V := by
      rw [show X = (T : R.lieAlgebra) - U from rfl, lie_sub, lie_self, htu, zero_sub, neg_neg]
    rw [he, lie_zero] at ht
    exact hplane.2.2.1 (by rw [← htv, ← ht, lie_zero])
  have hvx : ⁅V, X⁆ = X := by
    unfold X
    rw [lie_sub, ← lie_skew V (T : R.lieAlgebra), ← lie_skew V U, htv, hbr, neg_sub_neg]
  have hz (Z : h) (hZ : α Z = 0) : ⁅(Z : R.lieAlgebra), X⁆ = 0 := by
    let : IsLieAbelian h := R.isLieAbelian_of_isCartanSubalgebra hh.1
    have he : ⁅(Z : R.lieAlgebra), (T : R.lieAlgebra)⁆ = 0 := by
      rw [← LieSubalgebra.coe_bracket, trivial_lie_zero h h Z T]; rfl
    simp [X, lie_sub, he, (hplane.2.2.2.1 Z).1, hZ]
  have he (Y : h') (Z : h) (hZ : α Z = 0) (b : ℝ)
      (hb : (Y : R.lieAlgebra) = (Z : R.lieAlgebra) + b • V) :
      ⁅(Y : R.lieAlgebra), X⁆ = b • X := by
    rw [hb, add_lie, hz Z hZ, smul_lie, hvx, zero_add]
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hX
  let β : h' →ₗ[ℝ] ℂ := {
    toFun Y := (l ⁅(Y : R.lieAlgebra), X⁆ : ℝ)
    map_add' Y W := by simp [add_lie]
    map_smul' r Y := by simp [smul_lie, Complex.real_smul] }
  have hβ (Y : h') (Z : h) (hZ : α Z = 0) (b : ℝ)
      (hb : (Y : R.lieAlgebra) = (Z : R.lieAlgebra) + b • V) : β Y = b := by
    change (l ⁅(Y : R.lieAlgebra), X⁆ : ℂ) = _
    rw [he Y Z hZ b hb, map_smul, hl, smul_eq_mul, mul_one]
  have hn : β ≠ 0 := by
    have h := hβ ⟨V,hv⟩ 0 (map_zero _) 1 (by simp)
    intro hz
    simp [hz] at h
  have hmem : (1 : ℂ) ⊗ₜ[ℝ] X ∈ R.cartanRootSpace h' β := by
    rw [mem_cartanRootSpace]
    intro Y
    obtain ⟨Z,hZ,b,hb⟩ := (hc _).mp Y.property
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, he Y Z hZ b hb, hβ Y Z hZ b hb,
      ← TensorProduct.smul_tmul, Complex.real_smul, mul_one, TensorProduct.smul_tmul']
    simp
  have hnX : (1 : ℂ) ⊗ₜ[ℝ] X ≠ 0 := by
    intro he
    exact hX (by simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) he)
  have hr : R.IsCartanRoot h' β := ⟨hn, fun hbot => hnX (by simpa [hbot] using hmem)⟩
  refine ⟨β, ⟨hr, fun _ => Complex.ofReal_im _⟩, ?_, hβ⟩
  apply smul_left_injective ℂ hnX
  dsimp only
  have hg : R.adjoint g X = X := by rw [show X = (T : R.lieAlgebra) - U from rfl, map_sub, hst, hsu]
  rw [← complexAdjoint_eq_rootCharacter_smul hh' hr s hmem, complexAdjoint_tmul, hg, one_smul]

end Langlands.RealReductive.RealReductiveGroup
