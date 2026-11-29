import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitChange
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOffDiagonalBound

/-! # Quantitative support of a contracting upper-corner fiber -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

universe u v

variable (F : Type u) [NontriviallyNormedField F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] {e : A}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e

private theorem cornerProjection_levi_pair (l r : Levi) (x : A) :
    cornerProjection F e ((l : A) * x * (r : A)) =
      (l : A) * cornerProjection F e x * (r : A) := by
  have hl := (mem_centralizer_singleton_iff F).1 l.property
  have hr : (r : A) * (1 - e) = (1 - e) * (r : A) := by
    rw [mul_sub, sub_mul, mul_one, one_mul, (mem_centralizer_singleton_iff F).1 r.property]
  calc
    _ = (e * (l : A)) * x * ((r : A) * (1 - e)) := by
      simp only [cornerProjection_apply, mul_assoc]
    _ = _ := by rw [hl, hr]; simp only [cornerProjection_apply, mul_assoc]

private theorem cornerProjection_levi_zero (he : IsIdempotentElem e) (y : Levi) :
    cornerProjection F e (y : A) = 0 := by
  rw [cornerProjection_apply, (mem_centralizer_singleton_iff F).1 y.property, mul_assoc,
    (idempotent_mul_rules he).2.2.1, mul_zero]

private theorem cornerProjection_upper (he : IsIdempotentElem e) (z : Upper) :
    cornerProjection F e (z : A) = z := by
  obtain ⟨w, hw⟩ := z.property
  rw [← hw, cornerProjection_apply, cornerProjection_apply]
  simp only [mul_assoc, he.one_sub.eq, (idempotent_mul_rules he).2.2.2.2.1]

private theorem upper_mem_offDiagonal (he : IsIdempotentElem e) (z : Upper) :
    (z : A) ∈ offDiagonal F e := by
  obtain ⟨x, hx⟩ := z.property
  rw [← hx]
  obtain ⟨_, hfe, _, _, _, hfe', _, _⟩ := idempotent_mul_rules he
  simp only [mem_offDiagonal_iff, diagonalProjection_apply, cornerProjection_apply,
    mul_assoc, hfe, hfe', mul_zero, zero_mul, add_zero]

private theorem norm_mul_mul_bound (a x b : A) :
    ‖a * x * b‖ ≤ (‖a‖ * ‖b‖) * ‖x‖ :=
  (norm_mul_le _ _).trans <| calc
    _ ≤ (‖a‖ * ‖x‖) * ‖b‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by ring

/-- If inverse conjugation by a Levi unit contracts the upper corner, the
support of the conjugated affine fiber has a corresponding small radius.
The other unit factors contribute only their norms and inverse norms. -/
def IdempotentFiberSupportBoundProperty (F : Type u) [NontriviallyNormedField F]
    (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] (e : A) : Prop :=
  IsIdempotentElem e → ∀ K : Set (Subalgebra.centralizer F (Set.singleton e)),
    IsCompact K → ∀ S : Set A, IsCompact S →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ K, (y : A) ∈ regularSet F A →
      ∀ (a m : (Subalgebra.centralizer F (Set.singleton e))ˣ) (b : Aˣ) (δ : ℝ),
        0 ≤ δ → (∀ z : offDiagonalCorner F e, ‖upperCornerConj F a z‖ ≤ δ * ‖z‖) →
        ∀ z : offDiagonalCorner F e,
          let j := Units.map (Subalgebra.centralizer F (Set.singleton e)).val.toMonoidHom
          let V := conjugationLinearEquiv F (j a)
            (conjugationLinearEquiv F (j m) ((y : A) + (upperCornerAdjoint F y z : A)))
          conjugationLinearEquiv F b V ∈ S →
          ‖adjointEta F (y : A)‖ * ‖z‖ ≤ C * δ *
            (‖(b : A)‖ * ‖((b⁻¹ : Aˣ) : A)‖) *
            (‖(m.val : A)‖ * ‖((m⁻¹ : (Subalgebra.centralizer F (Set.singleton e))ˣ).val : A)‖)

/-- Let `A` be a finite-dimensional normed algebra over a complete nontrivially normed
field. If inverse conjugation by a Levi unit contracts the upper corner, the support of
the conjugated affine fiber at a Levi parameter regular in `A` has a corresponding small
radius. The other unit factors contribute only their norms and inverse norms. -/
def IdempotentFiberSupportBoundStatement (F : Type u) [NontriviallyNormedField F]
    [CompleteSpace F] (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] (e : A) : Prop :=
  IsIdempotentElem e → ∀ K : Set (Subalgebra.centralizer F (Set.singleton e)),
    IsCompact K → ∀ S : Set A, IsCompact S →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ K, (y : A) ∈ regularSet F A →
      ∀ (a m : (Subalgebra.centralizer F (Set.singleton e))ˣ) (b : Aˣ) (δ : ℝ),
        0 ≤ δ → (∀ z : offDiagonalCorner F e, ‖upperCornerConj F a z‖ ≤ δ * ‖z‖) →
        ∀ z : offDiagonalCorner F e,
          let j := Units.map (Subalgebra.centralizer F (Set.singleton e)).val.toMonoidHom
          let V := conjugationLinearEquiv F (j a)
            (conjugationLinearEquiv F (j m) ((y : A) + (upperCornerAdjoint F y z : A)))
          conjugationLinearEquiv F b V ∈ S →
          ‖adjointEta F (y : A)‖ * ‖z‖ ≤ C * δ *
            (‖(b : A)‖ * ‖((b⁻¹ : Aˣ) : A)‖) *
            (‖(m.val : A)‖ * ‖((m⁻¹ : (Subalgebra.centralizer F (Set.singleton e))ˣ).val : A)‖)

theorem idempotentFiberSupportBound [CompleteSpace F] [FiniteDimensional F A] :
    IdempotentFiberSupportBoundStatement F A e := by
  intro he K hK S hS
  obtain ⟨C₀, hC₀, hOff⟩ := regularOffDiagonalBound (F := F) (A := A) (e := e) he K hK
  obtain ⟨B₀, hB₀⟩ := hS.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let R := max 1 B₀
  let E := max 1 (‖e‖ * ‖1 - e‖)
  let C := C₀ * E * R
  have hR : 1 ≤ R := le_max_left _ _
  have hE : 1 ≤ E := le_max_left _ _
  refine ⟨C, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₀ hE) hR, ?_⟩
  intro y hy hReg a m b δ hδ hcontract z j V hW
  let W := conjugationLinearEquiv F b V
  let L := upperCornerAdjoint F y
  let p : Upper := ⟨cornerProjection F e V, cornerProjection_mem F e V⟩
  have hP : p = (upperCornerConj F a).symm ((upperCornerConj F m).symm (L z)) := by
    apply Subtype.ext
    change cornerProjection F e ((a.val : A) *
        ((m.val : A) * ((y : A) + (L z : A)) * ((m⁻¹ : Leviˣ).val : A)) *
        ((a⁻¹ : Leviˣ).val : A)) = _
    rw [cornerProjection_levi_pair F, cornerProjection_levi_pair F, map_add,
      cornerProjection_levi_zero F he, cornerProjection_upper F he, zero_add]
    rfl
  have hLz : L z = upperCornerConj F m (upperCornerConj F a p) := by
    rw [hP, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hVb : (((b⁻¹ : Aˣ) : A) * W * (b : A)) = V := by
    simp only [W, conjugationLinearEquiv_apply, mul_assoc,
      Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  let B := ‖(b : A)‖ * ‖((b⁻¹ : Aˣ) : A)‖
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hVNorm : ‖V‖ ≤ B * R := by
    rw [← hVb]
    have h := norm_mul_mul_bound ((b⁻¹ : Aˣ) : A) W (b : A)
    rw [mul_comm ‖((b⁻¹ : Aˣ) : A)‖ ‖(b : A)‖] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((hB₀ W hW).trans (le_max_right _ _)) hB)
  have hpNorm : ‖p‖ ≤ E * (B * R) := by
    change ‖e * V * (1 - e)‖ ≤ _
    exact (norm_mul_mul_bound e V (1 - e)).trans
      (mul_le_mul (le_max_right _ _) hVNorm (norm_nonneg _) (zero_le_one.trans hE))
  let M := ‖(m.val : A)‖ * ‖((m⁻¹ : Leviˣ).val : A)‖
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hLNorm : ‖L z‖ ≤ M * (δ * (E * (B * R))) := by
    rw [hLz]
    have hm := norm_mul_mul_bound ((m⁻¹ : Leviˣ).val : A) (upperCornerConj F a p : A) (m.val : A)
    rw [mul_comm ‖((m⁻¹ : Leviˣ).val : A)‖ ‖(m.val : A)‖] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left
      ((hcontract p).trans (mul_le_mul_of_nonneg_left hpNorm hδ)) hM)
  let z' : offDiagonal F e := ⟨z, upper_mem_offDiagonal F he z⟩
  have hOff' : ‖adjointEta F (y : A)‖ * ‖z‖ ≤ C₀ * ‖L z‖ := by
    have hEq : ((offDiagonalAdjoint F e y z' : offDiagonal F e) : A) = (L z : A) := by
      rw [offDiagonalAdjoint_apply, upperCornerAdjoint_apply]
    rw [← show ‖z'‖ = ‖z‖ from rfl, ← show ‖(L z : A)‖ = ‖L z‖ from rfl, ← hEq]
    exact hOff y hy hReg z'
  change ‖adjointEta F (y : A)‖ * ‖z‖ ≤ C * δ * B * M
  calc
    _ ≤ C₀ * ‖L z‖ := hOff'
    _ ≤ C₀ * (M * (δ * (E * (B * R)))) :=
      mul_le_mul_of_nonneg_left hLNorm (zero_le_one.trans hC₀)
    _ = _ := by dsimp only [C]; ring

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
