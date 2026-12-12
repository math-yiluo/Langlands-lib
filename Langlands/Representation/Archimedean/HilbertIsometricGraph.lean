import Langlands.Representation.Archimedean.UnitaryCommutant
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section

namespace Langlands.Archimedean.HilbertIsometricGraph

variable {S H₁ H₂ : Type*} [AddCommGroup S] [Module ℂ S]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

variable (i : S →ₗ[ℂ] H₁) (L : S →ₗ[ℂ] H₂)

private def pair : S →ₗ[ℂ] WithLp 2 (H₁ × H₂) :=
  (WithLp.linearEquiv 2 ℂ (H₁ × H₂)).symm.toLinearMap.comp (i.prod L)

/-- The Hilbert closure of the space of pairs `(i s, L s)`. -/
def closure : Submodule ℂ (WithLp 2 (H₁ × H₂)) :=
  (pair i L).range.topologicalClosure

instance [CompleteSpace H₁] [CompleteSpace H₂] : CompleteSpace (closure i L) :=
  (pair i L).range.isClosed_topologicalClosure.completeSpace_coe

/-- The pair map with codomain its Hilbert closure. -/
def inclusion : S →ₗ[ℂ] closure i L :=
  (pair i L).codRestrict (closure i L) fun s =>
    (pair i L).range.le_topologicalClosure (LinearMap.mem_range_self _ s)

theorem denseRange_inclusion : DenseRange (inclusion i L) := by
  have hrange : Subtype.val '' Set.range (inclusion i L) = Set.range (pair i L) := by
    rw [← Set.range_comp]
    rfl
  intro z
  rw [closure_subtype, hrange]
  exact z.2

/-- First coordinate of the closed subspace of pairs. -/
def fst : closure i L →L[ℂ] H₁ :=
  (WithLp.fstL 2 ℂ H₁ H₂).comp (closure i L).subtypeL

/-- Second coordinate of the closed subspace of pairs. -/
def snd : closure i L →L[ℂ] H₂ :=
  (WithLp.sndL 2 ℂ H₁ H₂).comp (closure i L).subtypeL

@[simp] theorem fst_inclusion (s : S) : fst i L (inclusion i L s) = i s := rfl

@[simp] theorem snd_inclusion (s : S) : snd i L (inclusion i L s) = L s := rfl

variable {i L}

private theorem norm_inclusion (a : S ≃ₗ[ℂ] S)
    (hi : ∀ s, ‖i (a s)‖ = ‖i s‖) (hL : ∀ s, ‖L (a s)‖ = ‖L s‖) (s : S) :
    ‖inclusion i L (a s)‖ = ‖inclusion i L s‖ := by
  change ‖pair i L (a s)‖ = ‖pair i L s‖
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖i (a s)‖ ^ 2 + ‖L (a s)‖ ^ 2) =
    Real.sqrt (‖i s‖ ^ 2 + ‖L s‖ ^ 2)
  rw [hi, hL]

section Isometry

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- A linear equivalence preserving both coordinate norms extends to a linear
isometry equivalence of the Hilbert closure. -/
def isometry (a : S ≃ₗ[ℂ] S)
    (hi : ∀ s, ‖i (a s)‖ = ‖i s‖) (hL : ∀ s, ‖L (a s)‖ = ‖L s‖) :
    closure i L ≃ₗᵢ[ℂ] closure i L :=
  a.extendOfIsometry (inclusion i L) (inclusion i L) (denseRange_inclusion i L)
    (denseRange_inclusion i L) (norm_inclusion a hi hL)

@[simp] theorem isometry_inclusion (a : S ≃ₗ[ℂ] S)
    (hi : ∀ s, ‖i (a s)‖ = ‖i s‖) (hL : ∀ s, ‖L (a s)‖ = ‖L s‖) (s : S) :
    isometry a hi hL (inclusion i L s) = inclusion i L (a s) :=
  a.extendOfIsometry_eq _ _ _ _ _ s

end Isometry

variable {G : Type*} [Group G]

private theorem norm_second (ρ : G →* (H₂ →L[ℂ] H₂))
    (hunit : ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w)
    (a : G → S ≃ₗ[ℂ] S) (hL : ∀ g s, L (a g s) = ρ g (L s)) (g : G) (s : S) :
    ‖L (a g s)‖ = ‖L s‖ := by
  rw [hL]
  exact (LinearMap.norm_map_iff_inner_map_map (ρ g)).mpr (hunit g) (L s)

/-- If the dense second coordinate intertwines an irreducible unitary action,
its extension to the Hilbert closure admits an equivariant continuous section. -/
theorem exists_equivariantSection [CompleteSpace H₁] [CompleteSpace H₂]
    (ρ : G →* (H₂ →L[ℂ] H₂))
    (hunit : ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w)
    (hirr : IsTopologicallyIrreducible ρ) (hdense : DenseRange L)
    (a : G → S ≃ₗ[ℂ] S) (hi : ∀ g s, ‖i (a g s)‖ = ‖i s‖)
    (hL : ∀ g s, L (a g s) = ρ g (L s)) :
    ∃ (b : G → closure i L ≃ₗᵢ[ℂ] closure i L) (r : H₂ →L[ℂ] closure i L),
      (∀ g s, b g (inclusion i L s) = inclusion i L (a g s)) ∧
      (∀ v, snd i L (r v) = v) ∧ (∀ g v, r (ρ g v) = b g (r v)) := by
  let Q := snd i L
  let b (g : G) := isometry (a g) (hi g) (norm_second ρ hunit a hL g)
  have hQ (g : G) (z : closure i L) : Q (b g z) = ρ g (Q z) := by
    refine (denseRange_inclusion i L).induction_on z
      (isClosed_eq (Q.continuous.comp (b g).continuous) ((ρ g).continuous.comp Q.continuous)) ?_
    intro s
    simpa [Q, b] using hL g s
  have hAdj (g : G) (v : H₂) : Q.adjoint (ρ g v) = b g (Q.adjoint v) := by
    apply ext_inner_right ℂ
    intro z
    obtain ⟨w, rfl⟩ := (b g).surjective z
    rw [ContinuousLinearMap.adjoint_inner_left, hQ, hunit,
      LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
  have hcomm (g : G) : Commute (Q.comp Q.adjoint) (ρ g) := by
    apply ContinuousLinearMap.ext
    intro v
    change Q (Q.adjoint (ρ g v)) = ρ g (Q (Q.adjoint v))
    rw [hAdj, hQ]
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute ρ hunit hirr _ hcomm
  have hscalar (v : H₂) : Q (Q.adjoint v) = c • v :=
    congrArg (fun T : H₂ →L[ℂ] H₂ => T v) hc
  have hc0 : c ≠ 0 := by
    intro hz
    let : Nontrivial H₂ := hirr.1
    obtain ⟨v, hv⟩ := exists_ne (0 : H₂)
    have hAdjv : Q.adjoint v = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [ContinuousLinearMap.adjoint_inner_left, hscalar, hz, zero_smul, inner_zero_right]
    have htest (w : H₂) : inner ℂ v w = 0 := by
      refine hdense.induction_on w (isClosed_eq (continuous_const.inner continuous_id)
        continuous_const) ?_
      intro s
      change inner ℂ v (Q (inclusion i L s)) = 0
      rw [← ContinuousLinearMap.adjoint_inner_left, hAdjv, inner_zero_left]
    exact hv ((inner_self_eq_zero (𝕜 := ℂ)).mp (htest v))
  refine ⟨b, c⁻¹ • Q.adjoint, fun g s => isometry_inclusion _ _ _ s, fun v => ?_,
    fun g v => ?_⟩
  · change Q (c⁻¹ • Q.adjoint v) = v
    rw [map_smul, hscalar, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · change c⁻¹ • Q.adjoint (ρ g v) = b g (c⁻¹ • Q.adjoint v)
    rw [hAdj, map_smul]

end Langlands.Archimedean.HilbertIsometricGraph
