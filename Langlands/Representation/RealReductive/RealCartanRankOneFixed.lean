import Langlands.Algebra.HarishChandra.SplitCartanOfReductive
import Langlands.Algebra.Sl2InvariantFormCoordinates
import Langlands.Representation.RealReductive.CartanRootAction
import Langlands.Representation.RealReductive.CartanRootSpaceDimension
import Langlands.Representation.RealReductive.ParabolicInductionParameters
import Langlands.Representation.RealReductive.RealCartanRootTriple

/-! # The real fixed Lie algebra at a rank-one Cartan wall -/

set_option autoImplicit false

noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra
open scoped BigOperators TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)

local notation "E₀" => P.positive
local notation "F₀" => R.daggerLie P.positive
local notation "H₀" => (P.coroot : R.lieAlgebra)
local notation "L" => R.complexLieAlgebra
local notation "H" => complexifiedLieSubalgebra h

/-- The real root triple has the ordinary split `sl₂` brackets. -/
theorem isSl2Triple : IsSl2Triple H₀ E₀ F₀ := by
  refine ⟨fun hz => ?_, P.bracket, ?_, ?_⟩
  · have he : P.coroot = 0 := Subtype.ext hz
    simpa [he] using P.coroot_value
  · simpa only [P.coroot_value, two_nsmul, two_smul] using P.positive_bracket P.coroot
  · simpa only [P.coroot_value, neg_smul, two_nsmul, two_smul] using P.negative_bracket P.coroot

private theorem tmul_one_ne_zero {X : R.lieAlgebra} (hX : X ≠ 0) : (1 : ℂ) ⊗ₜ[ℝ] X ≠ 0 := by
  intro he
  exact hX (by simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) he)

private theorem tmul_one_positive_mem_rootSpace (hα : R.IsRealCartanRoot h α) :
    (1 : ℂ) ⊗ₜ[ℝ] E₀ ∈ R.cartanRootSpace h α := by
  apply (R.mem_cartanRootSpace h).mpr
  intro Y
  have hr : ((α Y).re : ℂ) = α Y := Complex.ext (by simp) (by simp [hα.2 Y])
  rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, P.positive_bracket, TensorProduct.tmul_smul,
    ← hr]
  rfl

private theorem tmul_one_negative_mem_rootSpace (hα : R.IsRealCartanRoot h α) :
    (1 : ℂ) ⊗ₜ[ℝ] F₀ ∈ R.cartanRootSpace h (-α) := by
  apply (R.mem_cartanRootSpace h).mpr
  intro Y
  have hr : ((α Y).re : ℂ) = α Y := Complex.ext (by simp) (by simp [hα.2 Y])
  rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, P.negative_bracket, TensorProduct.tmul_smul,
    LinearMap.neg_apply, ← hr, ← Complex.ofReal_neg]
  rfl

private theorem exists_smul_of_mem_rootSpace (hh : R.IsThetaStableCartan h)
    {β : h →ₗ[ℝ] ℂ} (hβ : R.IsCartanRoot h β) {X Y : L}
    (hX : X ∈ R.cartanRootSpace h β) (hY : Y ∈ R.cartanRootSpace h β) (hY₀ : Y ≠ 0) :
    ∃ c : ℂ, c • Y = X := by
  have he : (ℂ ∙ Y) = R.cartanRootSpace h β := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hY)
    rw [R.finrank_cartanRootSpace_eq_one hh hβ, finrank_span_singleton hY₀]
  exact Submodule.mem_span_singleton.mp (he.symm ▸ hX)

/-- A Cartan element is on the wall for a single real root pair if its adjoint
root character takes the value one exactly on the two roots of that pair. -/
def IsRankOneCartanWall (α : h →ₗ[ℝ] ℂ) (b : R.cartanSubgroup h) : Prop :=
  ∀ β, R.IsCartanRoot h β → ((R.cartanRootCharacter h β b : ℂ) = 1 ↔ β = α ∨ β = -α)

private theorem mem_fixed_cartan_add_opposite_vectors (hh : R.IsThetaStableCartan h)
    (hα : R.IsRealCartanRoot h α) (b : R.cartanSubgroup h)
    (hb : IsRankOneCartanWall α b) {X : R.lieAlgebra} (hX : R.adjoint (b : G) X = X) :
    X ∈ h.toSubmodule ⊔ Submodule.span ℝ ({E₀, F₀} : Set R.lieAlgebra) := by
  classical
  obtain ⟨B⟩ := (R.isSplitCartan_complexified splitCartanOfReductive h hh.1).nonempty_weightBasis
  let e := (complexifiedLieSubalgebraEquiv h).toLinearEquiv
  let β (i : Fin B.n) : h →ₗ[ℝ] ℂ :=
    ((B.w i).comp e.toLinearMap).restrictScalars ℝ ∘ₗ TensorProduct.mk ℝ ℂ h 1
  have hroot (i : Fin B.n) : B.b i ∈ R.cartanRootSpace h (β i) := by
    apply (R.mem_cartanRootSpace h).mpr
    intro Y
    exact (LieModule.mem_weightSpace _ _).mp (B.mem i) (e (1 ⊗ₜ[ℝ] Y))
  have hβ (i : Fin B.n) (hi : β i ≠ 0) : R.IsCartanRoot h (β i) :=
    ⟨hi, fun h => B.b.ne_zero i (by simpa [h] using hroot i)⟩
  let c (i : Fin B.n) : ℂ := if β i = 0 then 1 else R.cartanRootCharacter h (β i) b
  have hdiag (i : Fin B.n) : R.complexAdjoint (b : G) (B.b i) = c i • B.b i := by
    by_cases hi : β i = 0
    · simpa only [c, ite_eq_left hi, one_smul] using
        complexAdjoint_eq_self_of_mem_zeroRootSpace hh.1 b (hi ▸ hroot i)
    · simpa only [c, ite_eq_right hi] using
        complexAdjoint_eq_cartanRootCharacter_smul hh (hβ i hi) b (hroot i)
  let x : L := (1 : ℂ) ⊗ₜ[ℝ] X
  have hxf : R.complexAdjoint (b : G) x = x := by rw [show x = _ from rfl, R.complexAdjoint_tmul, hX]
  let hre := R.complexLieAlgebraCoefficient Complex.reLm
  let W := h.toSubmodule ⊔ Submodule.span ℝ ({E₀, F₀} : Set R.lieAlgebra)
  have hterm (i : Fin B.n) : hre (B.b.repr x i • B.b i) ∈ W := by
    by_cases hz : B.b.repr x i = 0
    · simp [hz]
    have hcoord : (B.b.coord i).comp (R.complexAdjoint (b : G)).toLinearEquiv.toLinearMap =
        c i • (B.b.coord i) := by
      apply B.b.ext
      intro j
      change B.b.coord i (R.complexAdjoint (b : G) (B.b j)) = _
      rw [hdiag j, map_smul]
      by_cases hj : j = i
      · subst j
        rfl
      · simp [Module.Basis.coord_apply, Ne.symm hj]
    have hce := LinearMap.congr_fun hcoord x
    change B.b.repr (R.complexAdjoint (b : G) x) i = c i * B.b.repr x i at hce
    rw [hxf] at hce
    have hci : c i = 1 := mul_right_cancel₀ hz ((hce.symm).trans (one_mul _).symm)
    by_cases hi : β i = 0
    · have hZ := (R.cartanRootSpace h 0).smul_mem (B.b.repr x i) (hi ▸ hroot i)
      obtain ⟨U, V, hUV⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace hh.1 hZ
      have he : hre (B.b.repr x i • B.b i) = (U : R.lieAlgebra) := by
        rw [hUV]
        simp [hre]
      rw [he]
      exact (le_sup_left : h.toSubmodule ≤ W) U.property
    · have hχ : (R.cartanRootCharacter h (β i) b : ℂ) = 1 := by simpa [c, hi] using hci
      have hline {Y : R.lieAlgebra} (hY : Y ≠ 0)
          (hY' : (1 : ℂ) ⊗ₜ[ℝ] Y ∈ R.cartanRootSpace h (β i))
          (hm : Y ∈ ({E₀, F₀} : Set R.lieAlgebra)) :
          hre (B.b.repr x i • B.b i) ∈ W := by
        obtain ⟨z, hz⟩ := exists_smul_of_mem_rootSpace hh (hβ i hi) (hroot i) hY'
          (tmul_one_ne_zero hY)
        rw [← hz, smul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        change (B.b.repr x i * z).re • Y ∈ W
        exact W.smul_mem _ ((le_sup_right : Submodule.span ℝ ({E₀, F₀} : Set R.lieAlgebra) ≤ W)
          (Submodule.subset_span hm))
      rcases (hb _ (hβ i hi)).mp hχ with hplus | hminus
      · exact hline P.isSl2Triple.e_ne_zero
          (hplus.symm ▸ P.tmul_one_positive_mem_rootSpace hα) (by simp)
      · exact hline P.isSl2Triple.f_ne_zero
          (hminus.symm ▸ P.tmul_one_negative_mem_rootSpace hα) (by simp)
  have hsum : ∑ i, hre (B.b.repr x i • B.b i) ∈ W := Submodule.sum_mem _ (fun i _ => hterm i)
  rw [← map_sum, B.b.sum_repr] at hsum
  simpa [x, hre] using hsum

set_option maxHeartbeats 1000000 in
/-- On a wall for one real root pair, the fixed Lie algebra is the sum of
the common real root kernel and the three directions of the split triple. -/
theorem mem_fixedSubalgebra_iff_rankOneCartanWall (hh : R.IsThetaStableCartan h)
    (hα : R.IsRealCartanRoot h α) (b : R.cartanSubgroup h)
    (hb : IsRankOneCartanWall α b) (X : R.lieAlgebra) :
    X ∈ R.fixedSubalgebra (b : G) ↔
      ∃ (Z : h) (u v y : ℝ), (α Z).re = 0 ∧
        X = (Z : R.lieAlgebra) + (u • E₀ + v • F₀ + y • H₀) := by
  constructor
  · intro hx
    have hsum := P.mem_fixed_cartan_add_opposite_vectors hh hα b hb (R.mem_fixedSubalgebra.mp hx)
    obtain ⟨W, hW, V, hV, hWV⟩ := Submodule.mem_sup.mp hsum
    obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp hV
    let Y : h := ⟨W, hW⟩
    let y := (α Y).re / 2
    let Z := Y - y • P.coroot
    have hZ : (α Z).re = 0 := by
      simp [Z, y, Complex.sub_re, Complex.real_smul, Complex.mul_re,
        P.coroot_value]
    refine ⟨Z, u, v, y, hZ, ?_⟩
    change X = W - y • H₀ + (u • E₀ + v • F₀ + y • H₀)
    rw [← hWV, ← huv]
    abel
  · rintro ⟨Z, u, v, y, _, rfl⟩
    let K := R.fixedSubalgebra (b : G)
    have hcartan (Y : h) : (Y : R.lieAlgebra) ∈ K :=
      R.mem_fixedSubalgebra.mpr ((R.mem_cartanSubgroup.mp b.property) _ Y.property)
    have hp {β : h →ₗ[ℝ] ℂ} {Y : R.lieAlgebra}
        (hβ : R.IsCartanRoot h β) (he : β = α ∨ β = -α)
        (hY : (1 : ℂ) ⊗ₜ[ℝ] Y ∈ R.cartanRootSpace h β) : Y ∈ K := by
      have hc := (hb _ hβ).mpr he
      have h := complexAdjoint_eq_cartanRootCharacter_smul hh hβ b hY
      rw [hc, one_smul, R.complexAdjoint_tmul] at h
      exact R.mem_fixedSubalgebra.mpr <| by
        simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) h
    have he := hp hα.1 (Or.inl rfl) (P.tmul_one_positive_mem_rootSpace hα)
    have hFmem := P.tmul_one_negative_mem_rootSpace hα
    have hβ : R.IsCartanRoot h (-α) := ⟨neg_ne_zero.mpr hα.1.1, fun h =>
      tmul_one_ne_zero P.isSl2Triple.f_ne_zero (by simpa [h] using hFmem)⟩
    have hf := hp hβ (Or.inr rfl) hFmem
    exact K.add_mem (hcartan Z)
      (K.add_mem (K.add_mem (K.smul_mem u he) (K.smul_mem v hf)) (K.smul_mem y (hcartan P.coroot)))

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
