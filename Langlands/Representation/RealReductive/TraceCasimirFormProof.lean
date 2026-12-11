import Langlands.Representation.RealReductive.TraceCasimirFormStatement

/-!
# The trace form is a Casimir form: proof

`RealReductiveGroup.traceCasimirForm` is the Casimir form whose form is
`β(X, Y) = Tr(L_{X Y}) + Tr(L_{Y† X†})` on `𝔤`; `traceCasimirForm_spec` proves
`TraceCasimirFormStatement`.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

/-- `β` as a real bilinear form on `𝔤`. -/
def traceInvariantBilinForm : LinearMap.BilinForm ℝ R.lieAlgebra :=
  LinearMap.mk₂ ℝ (fun X Y : R.lieAlgebra => involutionInvariantForm R.dagger (X : 𝔸) (Y : 𝔸))
    (fun X₁ X₂ Y => by
      simp only [involutionInvariantForm, AddMemClass.coe_add, add_mul, mul_add, map_add]
      ring)
    (fun c X Y => by
      simp only [involutionInvariantForm, SetLike.val_smul, mul_add, smul_mul_assoc,
        mul_smul_comm, map_smul, smul_eq_mul])
    (fun X Y₁ Y₂ => by
      simp only [involutionInvariantForm, AddMemClass.coe_add, add_mul, mul_add, map_add]
      ring)
    (fun c X Y => by
      simp only [involutionInvariantForm, SetLike.val_smul, mul_add, smul_mul_assoc,
        mul_smul_comm, map_smul, smul_eq_mul])

@[simp]
theorem traceInvariantBilinForm_apply (X Y : R.lieAlgebra) :
    R.traceInvariantBilinForm X Y = involutionInvariantForm R.dagger (X : 𝔸) (Y : 𝔸) :=
  rfl

/-- `β` is invariant under conjugation by a unit of `𝔸`. -/
theorem involutionInvariantForm_conj (u : 𝔸ˣ) (x y : 𝔸) :
    involutionInvariantForm R.dagger ((u : 𝔸) * x * (u⁻¹ : 𝔸ˣ)) ((u : 𝔸) * y * (u⁻¹ : 𝔸ˣ)) =
      involutionInvariantForm R.dagger x y := by
  have hu : ((u⁻¹ : 𝔸ˣ) : 𝔸) * (u : 𝔸) = 1 := u.inv_mul
  have hdu : R.dagger (u : 𝔸) * R.dagger ((u⁻¹ : 𝔸ˣ) : 𝔸) = 1 := by
    rw [← AlgebraInvolution.apply_mul, hu, AlgebraInvolution.apply_one]
  simp only [involutionInvariantForm, AlgebraInvolution.apply_mul]
  congr 1
  · have : (u : 𝔸) * x * ((u⁻¹ : 𝔸ˣ) : 𝔸) * ((u : 𝔸) * y * ((u⁻¹ : 𝔸ˣ) : 𝔸)) =
        (u : 𝔸) * (x * y * ((u⁻¹ : 𝔸ˣ) : 𝔸)) := by
      calc _ = (u : 𝔸) * x * (((u⁻¹ : 𝔸ˣ) : 𝔸) * (u : 𝔸)) * y * ((u⁻¹ : 𝔸ˣ) : 𝔸) := by
            noncomm_ring
        _ = _ := by rw [hu]; noncomm_ring
    rw [this, regularTrace_mul_swap, mul_assoc, hu, mul_one]
  · set a := R.dagger (u : 𝔸)
    set b := R.dagger ((u⁻¹ : 𝔸ˣ) : 𝔸)
    have : b * (R.dagger y * a) * (b * (R.dagger x * a)) =
        b * (R.dagger y * R.dagger x * a) := by
      calc _ = b * R.dagger y * (a * b) * R.dagger x * a := by noncomm_ring
        _ = _ := by rw [hdu]; noncomm_ring
    rw [this, regularTrace_mul_swap, mul_assoc, hdu, mul_one]

/-- **The trace Casimir form** of `R`: `β(X, Y) = Tr(L_{X Y}) + Tr(L_{Y† X†})` on `𝔤`. -/
def traceCasimirForm : R.CasimirForm where
  form := R.traceInvariantBilinForm
  isSymm := ⟨fun X Y => involutionInvariantForm_comm R.dagger (X : 𝔸) (Y : 𝔸)⟩
  adjoint_invariant g X Y := by
    simp only [traceInvariantBilinForm_apply, coe_adjoint_apply]
    exact R.involutionInvariantForm_conj (R.toUnits g) X Y
  neg_of_mem_realKAlgebra X hX hX0 := by
    have hpos := involutionTraceForm_self_pos R.dagger_isPositive
      (x := (X : 𝔸)) (fun h => hX0 (Subtype.ext h))
    have hs : (-1 : ℝ) * -1 = 1 := by norm_num
    have hd : R.dagger (X : 𝔸) = (-1 : ℝ) • (X : 𝔸) := by
      rw [(R.mem_realKAlgebra).mp hX, neg_one_smul]
    rw [involutionTraceForm_eq_mul_invariantForm R.dagger hs hd] at hpos
    simp only [traceInvariantBilinForm_apply]
    linarith
  pos_of_mem_pSpace X hX hX0 := by
    have hpos := involutionTraceForm_self_pos R.dagger_isPositive
      (x := (X : 𝔸)) (fun h => hX0 (Subtype.ext h))
    have hs : (1 : ℝ) * 1 = 1 := by norm_num
    have hd : R.dagger (X : 𝔸) = (1 : ℝ) • (X : 𝔸) := by
      rw [(R.mem_pSpace).mp hX, one_smul]
    rw [involutionTraceForm_eq_mul_invariantForm R.dagger hs hd, one_mul] at hpos
    simpa only [traceInvariantBilinForm_apply] using hpos

@[simp]
theorem traceCasimirForm_form_apply (X Y : R.lieAlgebra) :
    R.traceCasimirForm.form X Y = involutionInvariantForm R.dagger (X : 𝔸) (Y : 𝔸) :=
  rfl

end RealReductiveGroup

/-- **The trace form is a Casimir form** (`TraceCasimirFormStatement`): the Casimir form
`R.traceCasimirForm` has form `β(X, Y) = Tr(L_{X Y}) + Tr(L_{Y† X†})`. -/
theorem traceCasimirForm_spec (R : RealReductiveGroup 𝔸 G) : TraceCasimirFormStatement R :=
  ⟨R.traceCasimirForm, R.traceCasimirForm_form_apply⟩

end Langlands.RealReductive
