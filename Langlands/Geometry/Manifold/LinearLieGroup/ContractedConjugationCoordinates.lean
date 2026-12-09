import Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar
import Langlands.Geometry.Manifold.LinearLieGroup.ParametricExponentialCoordinates
import Batteries.Tactic.OpenPrivate

/-! # Local conjugacy coordinates for a rescaled adjoint action -/

noncomputable section

open NormedSpace Set

set_option autoImplicit false

namespace Langlands.LinearLieGroup.IsExpLieAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)

open private conjugationContinuousMulEquiv conjugation_expG from
  Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar

private theorem expG_adjoint (a : G) (X : 𝔤) :
    h.expG (h.adjoint a X) = a * h.expG X * a⁻¹ :=
  (conjugation_expG h a X).symm

omit [FiniteDimensional ℝ 𝔸] in
private theorem hasFDerivAt_exp_comp_zero {f : ℝ × 𝔤 → 𝔸}
    {L : (ℝ × 𝔤) →L[ℝ] 𝔸} (hf : HasFDerivAt f L 0) (h₀ : f 0 = 0) :
    HasFDerivAt (fun p => exp (f p)) L 0 := by
  have he : HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (f 0) := by
    rw [h₀]
    exact hasFDerivAt_exp_zero
  exact (he.comp (0 : ℝ × 𝔤) hf).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

/-- Two rescalings of the same adjoint orbit give local coordinates through
the limiting parameter when the linearized group coordinate is the identity. -/
def ContractedConjugationCoordinatesStatement : Prop :=
  ∀ (a : ℝ → G) (q : ℝ → ℝ) (g : G) (L R : ℝ × 𝔤 → 𝔤)
    (L₀ R₀ D : 𝔤 →L[ℝ] 𝔤),
    ContDiff ℝ 1 L → ContDiff ℝ 1 R → L 0 = 0 → R 0 = 0 →
    HasFDerivAt L (L₀.comp (ContinuousLinearMap.snd ℝ ℝ 𝔤)) 0 →
    HasFDerivAt R (R₀.comp (ContinuousLinearMap.snd ℝ ℝ 𝔤)) 0 →
    (∀ X, h.adjoint g⁻¹ (L₀ X) + D X - R₀ X = X) →
    (∀ t X, h.adjoint (a t) (L (q t, X)) = R (q t, X)) →
    ∃ e : OpenPartialHomeomorph (ℝ × 𝔤) (ℝ × G),
      (0 : ℝ × 𝔤) ∈ e.source ∧ (0, g) ∈ e.target ∧
      ∀ p ∈ e.source, (e p).1 = p.1 ∧ ∀ t, p.1 = q t →
        IsConj (a t * (g * h.expG (D p.2))) (a t * (e p).2)

theorem contractedConjugationCoordinates : h.ContractedConjugationCoordinatesStatement := by
  intro a q g L R L₀ R₀ D hL hR hL₀ hR₀ hdL hdR hsum had
  let F (p : ℝ × 𝔤) : G := h.expG (L p) * (g * h.expG (D p.2)) * h.expG (-R p)
  have hF : Continuous F :=
    ((h.continuous_expG.comp hL.continuous).mul
      (continuous_const.mul (h.continuous_expG.comp (D.continuous.comp continuous_snd)))).mul
      (h.continuous_expG.comp hR.continuous.neg)
  have hF₀ : F 0 = g := by simp [F, hL₀, hR₀]
  let J := (h.adjoint g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap
  let S := ContinuousLinearMap.snd ℝ ℝ 𝔤
  let l (p : ℝ × 𝔤) : 𝔸 := (J (L p) : 𝔤)
  let d (p : ℝ × 𝔤) : 𝔸 := (D p.2 : 𝔤)
  let r (p : ℝ × 𝔤) : 𝔸 := (-R p : 𝔤)
  let M (p : ℝ × 𝔤) : 𝔸 := exp (l p) * exp (d p) * exp (r p)
  have hM (p : ℝ × 𝔤) : (((g⁻¹ * F p : G) : 𝔸ˣ) : 𝔸) = M p := by
    have he : g⁻¹ * F p =
        h.expG (h.adjoint g⁻¹ (L p)) * h.expG (D p.2) * h.expG (-R p) := by
      rw [expG_adjoint, inv_inv]
      dsimp only [F]
      group
    rw [he]
    rfl
  have hs (f : ℝ × 𝔤 → 𝔸) (hf : ContDiff ℝ 1 f) :
      ContDiff ℝ 1 (fun p => exp (f p)) := (contDiff_exp 𝔸).comp hf
  have hMc : ContDiff ℝ 1 M :=
    ((hs l (𝔤.subtypeL.contDiff.comp (J.contDiff.comp hL))).mul
      (hs d ((𝔤.subtypeL.comp (D.comp S)).contDiff))).mul
      (hs r (𝔤.subtypeL.contDiff.comp hR.neg))
  have hdl : HasFDerivAt l (𝔤.subtypeL.comp (J.comp (L₀.comp S))) 0 :=
    𝔤.subtypeL.hasFDerivAt.comp 0 (J.hasFDerivAt.comp 0 hdL)
  have hdd : HasFDerivAt d (𝔤.subtypeL.comp (D.comp S)) 0 :=
    (𝔤.subtypeL.comp (D.comp S)).hasFDerivAt
  have hdr : HasFDerivAt r (𝔤.subtypeL.comp (-(R₀.comp S))) 0 :=
    𝔤.subtypeL.hasFDerivAt.comp 0 hdR.neg
  have hl₀ : l 0 = 0 := by simp [l, hL₀]
  have hd₀ : d 0 = 0 := by simp [d]
  have hr₀ : r 0 = 0 := by simp [r, hR₀]
  have hMd : HasFDerivAt M (𝔤.subtypeL.comp S) 0 := by
    refine (((hasFDerivAt_exp_comp_zero hdl hl₀).fun_mul'
      (hasFDerivAt_exp_comp_zero hdd hd₀)).fun_mul'
      (hasFDerivAt_exp_comp_zero hdr hr₀)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp only [hl₀, hd₀, hr₀, exp_zero, mul_one, MulOpposite.op_one, one_smul, add_apply,
      ContinuousLinearMap.comp_apply, neg_apply, Submodule.subtypeL_apply, Submodule.coe_neg]
    have hv := congrArg (fun X : 𝔤 => (X : 𝔸)) (hsum p.2)
    rw [Submodule.coe_sub, Submodule.coe_add] at hv
    change -(R₀ p.2 : 𝔸) + ((D p.2 : 𝔸) + (h.adjoint g⁻¹ (L₀ p.2) : 𝔸)) = (p.2 : 𝔸)
    rw [← hv]
    abel
  have heM : (fun p => (((g⁻¹ * F p : G) : 𝔸ˣ) : 𝔸)) = M := funext hM
  rw [← heM] at hMc hMd
  obtain ⟨e, he₀, heg, he⟩ :=
    h.parametricExponentialCoordinates g F hF hF₀ hMc.contDiffAt hMd
  refine ⟨e, he₀, heg, fun p hp => ?_⟩
  rw [he hp]
  refine ⟨rfl, fun t ht => ?_⟩
  have hconj := expG_adjoint h (a t) (L p)
  have hLR : h.adjoint (a t) (L p) = R p := by
    simpa only [← ht, Prod.eta] using had t p.2
  rw [hLR] at hconj
  have hleft : a t * h.expG (L p) = h.expG (R p) * a t := by
    rw [hconj, mul_assoc, inv_mul_cancel, mul_one]
  apply isConj_iff.mpr
  refine ⟨h.expG (R p), ?_⟩
  change h.expG (R p) * (a t * (g * h.expG (D p.2))) * (h.expG (R p))⁻¹ =
    a t * F p
  dsimp only [F]
  rw [expG_neg, ← mul_assoc (h.expG (R p)) (a t), ← hleft]
  simp only [mul_assoc]

end Langlands.LinearLieGroup.IsExpLieAlgebra
