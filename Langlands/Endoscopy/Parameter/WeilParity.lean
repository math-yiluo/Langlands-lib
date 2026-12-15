import Langlands.Endoscopy.Parameter.NormalizedGamma
import Langlands.Endoscopy.Parameter.ConjugateDuality
import Langlands.LocalFactor.WeilDeligneCorrectionSubquotientProof
import Langlands.Endoscopy.ArthurGammaSign
import Langlands.Endoscopy.Parameter.AssociatedLProof

/-! # Parity for the actual quadratic Weil action -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {N : ℕ}

namespace QuadraticWeilLift
variable (s : QuadraticWeilLift F E)

/-- The conjugation and square in Mok's pairing convention. -/
def weilData : ConjugationData (weilSubgroup F E) :=
  ⟨s.action, s.square, s.action_square, s.action_action⟩

theorem weilData_translate (a : weilSubgroup F E) :
    (s.translate a).weilData = s.weilData.changeLift a := by
  have hc : (s.translate a).action = s.action.trans (MulAut.conj a⁻¹) := by
    apply MulEquiv.ext
    intro x
    rw [s.translate_action, MulEquiv.trans_apply, MulAut.conj_apply, inv_inv]
  unfold weilData ConjugationData.changeLift
  simp only [hc, translate_square]

/-- The induced data on the nonarchimedean Langlands group. -/
def lData : ConjugationData (LSource nonarchimedean (weilSubgroup F E)) :=
  s.weilData.prodTrivial SL₂

/-- The further extension to the Arthur factor. -/
def aData : ConjugationData (ASource nonarchimedean (weilSubgroup F E)) :=
  s.lData.prodTrivial SL₂

end QuadraticWeilLift

variable (D : ConjugationData (weilSubgroup F E)) (φ : LRep nonarchimedean (weilSubgroup F E) N)

/-- Transpose Mok's pairing and lift it to the universe of the Weil–Deligne pair. -/
def liftInvariantPairing (B : LinearMap.BilinForm ℂ (Fin N → ℂ))
    (hB : IsInvariantPairing (D.prodTrivial SL₂) φ.val B) : ConjugatePairing.{u,v} F E D.c φ where
  form := LinearMap.BilinForm.toDual _ (hB.1.flip.congr ULift.moduleEquiv.symm)
  invariant w d x y := hB.2 (w,d) y.down x.down

theorem invariantPairing_iff : (∃ B, IsInvariantPairing (D.prodTrivial SL₂) φ.val B) ↔
    Nonempty (ConjugatePairing.{u,v} F E D.c φ) := by
  refine ⟨fun ⟨B, hB⟩ => ⟨liftInvariantPairing D φ B hB⟩, ?_⟩
  rintro ⟨C⟩
  let B : LinearMap.BilinForm ℂ (parameterSpace.{max u v} N) := C.form.toLinearMap
  have h : B.Nondegenerate := LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
    (LinearMap.ker_eq_bot.mpr C.form.injective)
  refine ⟨_, h.flip.congr ULift.moduleEquiv, ?_⟩
  rintro ⟨w,d⟩ x y
  exact C.invariant w d (ULift.up y) (ULift.up x)

/-- The comparison of Lemma 1.7.3 in the invariant pairing formulation.
The identity action and the action of a quadratic lift both preserve the norm. -/
theorem invariantGamma_sign (φ' : LRep nonarchimedean (weilSubgroup F E) N)
    (hc : ∀ w, normCharacter F E (D.c w) = normCharacter F E w)
    (h : ∃ B, IsInvariantPairing (D.prodTrivial SL₂) φ.val B)
    (h' : ∃ B, IsInvariantPairing (D.prodTrivial SL₂) φ'.val B)
    (g : ComplexGL N) (hg : ∀ w, g * artinLambda F E φ w = artinLambda F E φ' w * g)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E) :
    ∃ a : ℂ, (a = 1 ∨ a = -1) ∧ ExtendsAtZero (fun z =>
      normalizedGamma.{u,v} F E φ ψ μ z / normalizedGamma.{u,v} F E φ' ψ μ z) a := by
  obtain ⟨B₁⟩ := (invariantPairing_iff.{u,v} D φ).mp h
  obtain ⟨B₂⟩ := (invariantPairing_iff.{u,v} D φ').mp h'
  let t := normalizedSystem.{u,v} F
  exact parameterGamma_sign F E D.c φ t.val.1 t.val.2 t.property ψ μ wdCorrectionSubquotient
    gammaSign φ' B₁ B₂ g hg (parameterFrobenius F E) hc

namespace QuadraticWeilLift
variable (s : QuadraticWeilLift F E)

theorem artinNorm_action (w : weilSubgroup F E) :
    (artinNorm F E).norm (s.action w) = (artinNorm F E).norm w := by
  change (padicNorm F).norm (s.action w).val = (padicNorm F).norm w.val
  rw [action_val, map_mul, map_mul, map_inv, mul_comm _ ((padicNorm F).norm w.val),
    mul_assoc, inv_mul_cancel₀ ((padicNorm F).positive s.w).ne', mul_one]

theorem diagonal_action (w : weilSubgroup F E) :
    (artinNorm F E).diagonal (s.action w) = (artinNorm F E).diagonal w := by
  have h : (artinNorm F E).half (s.action w) = (artinNorm F E).half w :=
    congrArg Real.sqrt (s.artinNorm_action w)
  apply Subtype.ext
  have hn (x : weilSubgroup F E) : ((artinNorm F E).half x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ((artinNorm F E).positive x)).ne'
  change (Matrix.SpecialLinearGroup.diag2 ((artinNorm F E).half (s.action w) : ℂ) (hn _)).val =
    (Matrix.SpecialLinearGroup.diag2 ((artinNorm F E).half w : ℂ) (hn _)).val
  simp [Matrix.SpecialLinearGroup.diag2n_coe, h]

variable (A : ARep nonarchimedean (weilSubgroup F E) N) {η : ℂ}

theorem swap_hasParity (h : HasParity s.aData A.val η) :
    HasParity s.aData (swapRep A).val η := by
  obtain ⟨hη, B, ⟨hB, hi⟩, ht⟩ := h
  refine ⟨hη, B, ⟨hB, ?_⟩, ht⟩
  rintro ⟨⟨w,d⟩,a⟩ x y
  exact hi ((w,a),d) x y

theorem associated_invariant (h : HasParity s.aData A.val η) :
    ∃ B, IsInvariantPairing s.lData (associatedHom (artinNorm F E) A.val) B := by
  obtain ⟨_, B, ⟨hB, hi⟩, _⟩ := h
  refine ⟨B, hB, ?_⟩
  rintro ⟨w,d⟩ x y
  change B (Matrix.mulVec (A.val ((s.action w,d), (artinNorm F E).diagonal (s.action w))).val x)
    (Matrix.mulVec (A.val ((w,d), (artinNorm F E).diagonal w)).val y) = B x y
  rw [diagonal_action]
  exact hi ((w,d), (artinNorm F E).diagonal w) x y

end QuadraticWeilLift

variable (A : ARep nonarchimedean (weilSubgroup F E) N)

/-- The L-representation obtained by inserting the Artin norm in the Arthur factor. -/
def associatedArtinRep : LRep nonarchimedean (weilSubgroup F E) N :=
  ⟨associatedHom (artinNorm F E) A.val, isL_associatedHom (artinNorm F E) A.property.1⟩

/-- Both restrictions evaluate at the same diagonal in the two copies of SL₂. -/
theorem swap_artinLambda :
    artinLambda F E (associatedArtinRep A) = artinLambda F E (associatedArtinRep (swapRep A)) := rfl

/-- Specialization of the gamma comparison to the interchange of the two copies of SL₂. -/
theorem QuadraticWeilLift.swap_normalizedGamma_sign
    (s : QuadraticWeilLift F E) {η : ℂ} (h : HasParity s.aData A.val η)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E) :
    ∃ a : ℂ, (a = 1 ∨ a = -1) ∧ ExtendsAtZero (fun z =>
      normalizedGamma.{u,v} F E (associatedArtinRep A) ψ μ z /
        normalizedGamma.{u,v} F E (associatedArtinRep (swapRep A)) ψ μ z) a := by
  exact invariantGamma_sign s.weilData (associatedArtinRep A) (associatedArtinRep (swapRep A))
    s.norm_action (s.associated_invariant A h)
    (s.associated_invariant (swapRep A) (s.swap_hasParity A h)) 1
    (fun w => by rw [one_mul, mul_one]; rfl) ψ μ

section Restriction
open Matrix

/-- Restriction to a conjugation-equivariant subgroup, correcting the square of the lift. -/
theorem HasParity.pullback {Γ : Type u} {Δ : Type v} [Group Γ] [Group Δ]
    {D : ConjugationData Γ} {D' : ConjugationData Δ} {N : ℕ} {ρ : Γ →* ComplexGL N}
    {η : ℂ} (h : HasParity D ρ η) (f : Δ →* Γ) (t : Γ)
    (hc : ∀ g, f (D'.c g) = D.c (f g)) (ht : D.c t = t)
    (hcomm : ∀ g, Commute t (f g)) (hd : t * (t * f D'.d) = D.d) :
    HasParity D' (ρ.comp f) η := by
  obtain ⟨hη, B, ⟨hB, hi⟩, hp⟩ := h
  refine ⟨hη, B.comp LinearMap.id (ρ t).val.mulVecLin, ⟨?_, ?_⟩, ?_⟩
  · apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro x hx
    apply hB.1 x
    intro y
    specialize hx ((ρ t⁻¹).val *ᵥ y)
    change B x ((ρ t).val *ᵥ (ρ t⁻¹).val *ᵥ y) = 0 at hx
    rwa [mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
      Units.val_one, one_mulVec] at hx
  · intro g x y
    change B ((ρ (f (D'.c g))).val *ᵥ x) ((ρ t).val *ᵥ (ρ (f g)).val *ᵥ y) =
      B x ((ρ t).val *ᵥ y)
    rw [hc, mulVec_mulVec, ← Units.val_mul, (hcomm g).map ρ |>.eq, Units.val_mul,
      ← mulVec_mulVec]
    exact hi (f g) x _
  · intro x y
    change B x ((ρ t).val *ᵥ y) = η * B y ((ρ t).val *ᵥ (ρ (f D'.d)).val *ᵥ x)
    rw [hp x, ← hi t y, ht, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul,
      ← Units.val_mul, ← map_mul, ← map_mul, mul_assoc, hd]

namespace QuadraticWeilLift
variable (s : QuadraticWeilLift F E)

theorem diagonal_commute (w : weilSubgroup F E) :
    Commute ((padicNorm F).diagonal s.w) ((artinNorm F E).diagonal w) := by
  have h := s.diagonal_action w
  change (padicNorm F).diagonal (s.action w).val = (padicNorm F).diagonal w.val at h
  rw [action_val, map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_iff_eq_mul] at h
  exact h.symm

theorem diagonal_square :
    (artinNorm F E).diagonal s.square = (padicNorm F).diagonal s.w ^ 2 :=
  map_pow (padicNorm F).diagonal s.w 2

/-- The corrected pairing has the same parity even if the lift has nontrivial norm. -/
theorem associated_hasParity (A : ARep nonarchimedean (weilSubgroup F E) N) {η : ℂ}
    (h : HasParity s.aData A.val η) :
    HasParity s.lData (associatedHom (artinNorm F E) A.val) η := by
  refine h.pullback ((MonoidHom.id _).prod ((artinNorm F E).diagonal.comp
    (weilProj nonarchimedean (weilSubgroup F E))))
    (1, ((padicNorm F).diagonal s.w)⁻¹) ?_ ?_ ?_ ?_
  · rintro ⟨w,d⟩
    exact Prod.ext rfl (s.diagonal_action w)
  · exact Prod.ext (map_one s.lData.c) rfl
  · rintro ⟨w,d⟩
    exact Prod.ext ((Commute.one_left _).eq) (s.diagonal_commute w).inv_left.eq
  · apply Prod.ext
    · exact (one_mul _).trans (one_mul _)
    · change ((padicNorm F).diagonal s.w)⁻¹ *
        (((padicNorm F).diagonal s.w)⁻¹ * (artinNorm F E).diagonal s.square) = 1
      rw [diagonal_square, sq, inv_mul_cancel_left, inv_mul_cancel]

end QuadraticWeilLift
end Restriction
end Langlands.Endoscopy.Parameter
