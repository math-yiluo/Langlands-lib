import Langlands.Geometry.Manifold.LinearLieGroup.AdjointModularCharacter

/-!
# Haar modulus of an automorphism that is linear in exponential coordinates

Let `G ⊆ 𝔸ˣ` be a subgroup with exponential Lie algebra `V` (`IsExpLieAlgebra G V`). A continuous
multiplicative equivalence `e : G ≃ₜ* G` with `e (exp X) = exp (T X)` for a linear equivalence
`T : V ≃ V` scales Haar measure by `|det T|`: `mulEquivHaarChar e = |det T|`
(`mulEquivHaarChar_eq_absDet`). The proof compares the Haar masses of shrinking exponential
boxes, as in `modularCharacter_eq_absDetAdjoint`, which is the case of inner conjugation.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.LinearLieGroup.IsExpLieAlgebra

open Filter MeasureTheory MeasureTheory.Measure Set Metric
open scoped NNReal Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] [FiniteDimensional ℝ A]
  {G : Subgroup Aˣ} {V : Submodule ℝ A} (h : IsExpLieAlgebra G V)

local notation "d" => Module.finrank ℝ V

local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A

/-- **Haar modulus in exponential coordinates.** If a continuous multiplicative equivalence
`e` of `G` acts in exponential coordinates by a linear equivalence `T` of the Lie algebra,
`e (exp X) = exp (T X)`, then it scales Haar measure by `|det T|`. -/
theorem mulEquivHaarChar_eq_absDet (e : G ≃ₜ* G) (T : V ≃ₗ[ℝ] V)
    (hexp : ∀ X : V, e (h.expG X) = h.expG (T X)) :
    letI : LocallyCompactSpace G := h.locallyCompactSpace
    letI : MeasurableSpace G := borel G
    haveI : BorelSpace G := ⟨rfl⟩
    (mulEquivHaarChar e : ℝ) = |T.toLinearMap.det| := by
  let : LocallyCompactSpace G := h.locallyCompactSpace
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := haar
  let a := mulEquivHaarChar e
  let b := Module.finBasis ℝ V
  let b' := b.map T
  have hbox (ε : ℝ) : e '' h.exponentialBox b ε = h.exponentialBox b' ε := by
    unfold exponentialBox
    rw [← image_comp]
    apply EqOn.image_eq
    intro x _
    simp only [Function.comp_apply, b', Module.Basis.map_equivFun, LinearEquiv.symm_trans_apply,
      LinearEquiv.symm_symm, hexp]
  have hvol (ε : ℝ) :
      μ.real (h.exponentialBox b' ε) = (a : ℝ) * μ.real (h.exponentialBox b ε) := by
    rw [← hbox]
    have hc : μ.comap e (h.exponentialBox b ε) = μ (e '' h.exponentialBox b ε) :=
      e.toHomeomorph.measurableEmbedding.comap_apply _ _
    rw [measureReal_def, ← hc, ← measureReal_def]
    rw [← mulEquivHaarChar_smul_eq_comap μ e, measureReal_nnreal_smul_apply]
  obtain ⟨c, hc, hlim⟩ := h.exists_expHaarVolumeLimit μ b
  change ∀ B : Module.Basis (Fin d) ℝ V,
    Tendsto (fun ε : ℝ => μ.real (h.exponentialBox B ε) / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 (c * |(B.equivFun.symm.trans b.equivFun).toLinearMap.det|)) at hlim
  have hb : (b.equivFun.symm.trans b.equivFun).toLinearMap.det = 1 := by simp
  have hb' : (b'.equivFun.symm.trans b.equivFun).toLinearMap.det = T.toLinearMap.det := by
    have he : b'.equivFun.symm.trans b.equivFun = (b.equivFun.symm.trans T).trans b.equivFun := by
      ext x
      simp [b', Module.Basis.map_equivFun]
    rw [he]
    simpa only [LinearEquiv.coe_det] using congrArg Units.val (LinearEquiv.det_conj T b.equivFun)
  have h₁ : Tendsto (fun ε : ℝ => μ.real (h.exponentialBox b ε) / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 c) := by simpa only [hb, abs_one, mul_one] using hlim b
  have h₂ : Tendsto (fun ε : ℝ => μ.real (h.exponentialBox b' ε) / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 ((a : ℝ) * c)) := by
    simpa only [hvol, mul_div_assoc] using (tendsto_const_nhds (x := (a : ℝ))).mul h₁
  change (a : ℝ) = |T.toLinearMap.det|
  apply mul_right_cancel₀ hc.ne'
  exact tendsto_nhds_unique h₂ (by simpa only [hb', mul_comm c] using hlim b')

/-- Conjugation `Y ↦ a Y a⁻¹` of the ambient algebra. -/
private def unitConj (a : Aˣ) : A ≃ₗ[ℝ] A :=
  (Units.mulLeftLinearEquiv ℝ A a).trans (Units.mulRightLinearEquiv ℝ a⁻¹)

omit [FiniteDimensional ℝ A] in
include h in
private theorem unitConj_mem {a : Aˣ} (ha : a ∈ Subgroup.normalizer (G : Set Aˣ)) {X : A}
    (hX : X ∈ V) : unitConj a X ∈ V := by
  have hX' : X ∈ lieAlgebra G := by
    rw [← h.coe_eq_lieAlgebra]
    exact hX
  change ∀ t : ℝ, expUnit A (t • X) ∈ G at hX'
  change unitConj a X ∈ (V : Set A)
  rw [h.coe_eq_lieAlgebra]
  intro t
  have hs : t • (unitConj a X) = (a : A) * (t • X) * ((a⁻¹ : Aˣ) : A) := by
    change t • ((a : A) * X * ((a⁻¹ : Aˣ) : A)) = _
    rw [mul_smul_comm, smul_mul_assoc]
  have he : expUnit A (t • unitConj a X) = a * expUnit A (t • X) * a⁻¹ := by
    apply Units.ext
    change NormedSpace.exp (t • unitConj a X) =
      (a : A) * NormedSpace.exp (t • X) * ((a⁻¹ : Aˣ) : A)
    rw [hs, NormedSpace.exp_units_conj]
  rw [he]
  exact (Subgroup.mem_normalizer_iff.mp ha _).mp (hX' t)

/-- Conjugation by an element `a` of the normalizer of `G` restricts to a linear equivalence
of the Lie algebra `V` of `G`. -/
def normalizerAdjoint (a : Aˣ) (ha : a ∈ Subgroup.normalizer (G : Set Aˣ)) : V ≃ₗ[ℝ] V :=
  (unitConj a).ofSubmodules V V (by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact unitConj_mem h ha hY
    · intro hX
      refine ⟨unitConj a⁻¹ X, unitConj_mem h (Subgroup.inv_mem _ ha) hX, ?_⟩
      change (a : A) * (((a⁻¹ : Aˣ) : A) * X * ((a⁻¹⁻¹ : Aˣ) : A)) * ((a⁻¹ : Aˣ) : A) = X
      rw [inv_inv]
      calc
        _ = ((a : A) * ((a⁻¹ : Aˣ) : A)) * X * ((a : A) * ((a⁻¹ : Aˣ) : A)) := by
          simp only [mul_assoc]
        _ = X := by rw [a.mul_inv, one_mul, mul_one])

@[simp] theorem normalizerAdjoint_val (a : Aˣ) (ha : a ∈ Subgroup.normalizer (G : Set Aˣ))
    (X : V) : (h.normalizerAdjoint a ha X : A) = (a : A) * (X : A) * ((a⁻¹ : Aˣ) : A) :=
  rfl

/-- **The Haar modulus of conjugation by a normalizing element** is the absolute determinant of
its action on the Lie algebra. -/
theorem mulEquivHaarChar_normalizerConj (a : Aˣ)
    (ha : a ∈ Subgroup.normalizer (G : Set Aˣ)) :
    letI : LocallyCompactSpace G := h.locallyCompactSpace
    letI : MeasurableSpace G := borel G
    haveI : BorelSpace G := ⟨rfl⟩
    (mulEquivHaarChar (HaarModulus.normalizerConj G ⟨a, ha⟩) : ℝ) =
      |(h.normalizerAdjoint a ha).toLinearMap.det| := by
  apply h.mulEquivHaarChar_eq_absDet
  intro X
  apply Subtype.ext
  apply Units.ext
  change (a : A) * NormedSpace.exp (X : A) * ((a⁻¹ : Aˣ) : A) =
    NormedSpace.exp (h.normalizerAdjoint a ha X : A)
  rw [h.normalizerAdjoint_val, NormedSpace.exp_units_conj]

end Langlands.LinearLieGroup.IsExpLieAlgebra
