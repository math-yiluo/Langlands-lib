import Langlands.Global.HermitianWignerDilation
import Langlands.Global.HermitianWignerModulation

/-! # Permutations of Hermitian Wigner tests -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal.SchwartzBruhatProof Langlands.Automorphic.CuspidalWhittaker
variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

variable (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
local notation "P" => adelicFramePairing σ a
local notation "F" => phaseFourier (frameHaar b) P
local notation "μ₀" => frameHaar b

/-- The space on which Fourier transformation, dilation and modulation act. -/
abbrev FrameWignerSpace := {f : Z → ℂ // IsFrameWignerTest b σ a f}

local notation "W" => FrameWignerSpace b σ a
local notation "G" => Equiv.Perm W
local notation "H" => Equiv.Perm (Z × Z)

/-- Simultaneous action on tests and phase space preserving Wigner magnitudes. -/
def FrameWignerCovariant (g : G) (M : H) : Prop :=
  ∀ (f : W) (p : Z × Z), ‖phaseWigner μ₀ P (g f).val (M p).1 (M p).2‖ =
    ‖phaseWigner μ₀ P f.val p.1 p.2‖

section Group
variable {b σ a}

theorem FrameWignerCovariant.mul {g g' : G} {M M' : H} (h : FrameWignerCovariant b σ a g M)
    (h' : FrameWignerCovariant b σ a g' M') : FrameWignerCovariant b σ a (g * g') (M * M') :=
  fun f p => (h (g' f) (M' p)).trans (h' f p)

theorem FrameWignerCovariant.inv {g : G} {M : H} (h : FrameWignerCovariant b σ a g M) :
    FrameWignerCovariant b σ a g⁻¹ M⁻¹ := by
  intro f p
  simpa using (h (g⁻¹ f) (M⁻¹ p)).symm
end Group

/-- Forward action on phase points for Fourier transformation. -/
def framePhaseRotation : H where
  toFun p := (-p.2,p.1)
  invFun p := (p.2,-p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- Forward action on phase points for positive dilation. -/
def framePhaseScale (t : ℝ) (ht : 0 < t) : H where
  toFun p := (frameStretch t⁻¹ p.1,frameStretch t p.2)
  invFun p := (frameStretch t p.1,frameStretch t⁻¹ p.2)
  left_inv p := by simp [smul_inv_smul₀ ht.ne',inv_smul_smul₀ ht.ne']
  right_inv p := by simp [smul_inv_smul₀ ht.ne',inv_smul_smul₀ ht.ne']

/-- Forward action on phase points for a frequency shift. -/
def framePhaseShear (S : Z → Z) : H where
  toFun p := (p.1,p.2 + S p.1)
  invFun p := (p.1,p.2 - S p.1)
  left_inv p := by simp
  right_inv p := by simp

variable [IsSimpleRing B] (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind)

omit [IsSimpleRing B] [Module.Finite ℚ B] in
private theorem conjugate_pairing (x y : Z) :
    (P y x : ℂ) = star (P (-x) y : ℂ) := by
  have he : P 0 y = 1 := by
    have h := adelicFramePairing_add_left σ a 0 0 y
    rw [zero_add] at h
    exact (mul_left_cancel (show P 0 y * P 0 y = P 0 y * 1 by rw [← h,mul_one]))
  have hn : P (-x) y = (P x y)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← adelicFramePairing_add_left,add_neg_cancel,he]
  rw [adelicFramePairing_swap,hn,Circle.coe_inv_eq_conj]
  exact (star_star _).symm

/-- Fourier transformation on the test space. -/
def frameWignerFourierMap (ha : IsUnit (a : B)) (f : W) : W := ⟨F f.val,f.property.fourier ha⟩

local notation "J" => frameWignerFourierMap b σ a ha

private theorem twice_fourier (f : W) (x : Z) : (J (J f)).val x = f.val (-x) := by
  rw [← frameFourier_inversion b σ a ha f.val f.property.row (J f).property.row (-x)]
  change (∫ y, F f.val y * (P y x : ℂ) ∂μ₀) = _
  exact integral_congr_ae (ae_of_all _ fun y => congrArg (F f.val y * ·) (conjugate_pairing σ a x y))

private theorem four_fourier (f : W) : J (J (J (J f))) = f := by
  apply Subtype.ext
  funext x
  rw [twice_fourier,twice_fourier,neg_neg]

/-- Fourier transformation with its cube as inverse. -/
def frameWignerFourier (ha : IsUnit (a : B)) : G where
  toFun := frameWignerFourierMap b σ a ha
  invFun f := frameWignerFourierMap b σ a ha (frameWignerFourierMap b σ a ha (frameWignerFourierMap b σ a ha f))
  left_inv := four_fourier b σ a ha
  right_inv := four_fourier b σ a ha

private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : MeasurableAdd₂ Z := ⟨continuous_add.measurable⟩
private local instance : (frameHaar b).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
private local instance : (frameHaar b).IsNegInvariant :=
  IsAddHaarMeasure.isNegInvariant_of_regular _

theorem frameWignerCovariant_fourier : FrameWignerCovariant b σ a (frameWignerFourier b σ a ha)
    framePhaseRotation := by
  rintro f ⟨x,y⟩
  change ‖phaseWigner μ₀ P (F f.val) (-y) x‖ = ‖phaseWigner μ₀ P f.val x y‖
  have h := f.property.row
  have h' := (J f).property.row
  rw [phaseWigner_fourier μ₀ P f.val (adelicFramePairing_add_right σ a) (adelicFramePairing_swap σ a)
    (measurable_framePairing σ a) h.1.measurable h.2.1 h'.1.measurable h'.2.1
    (frameFourier_inversion b σ a ha f.val h h'),neg_neg,norm_mul,Circle.norm_coe,one_mul]

omit [IsSimpleRing B] [Module.Finite ℚ B] in
private theorem dilation_cancel {t : ℝ} (ht : 0 < t) (f : Z → ℂ) :
    adelicFrameDilation σ t⁻¹ (adelicFrameDilation σ t f) = f := by
  funext z
  simp [adelicFrameDilation,smul_inv_smul₀ ht.ne']
  exact inv_mul_cancel_left₀ (by exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne')) _

/-- Normalized positive dilation as a permutation. -/
def frameWignerDilation (hσ : σ.IsSecondKind) (t : ℝ) (ht : 0 < t) : G where
  toFun f := ⟨adelicFrameDilation σ t f.val, f.property.dilation hσ ht⟩
  invFun f := ⟨adelicFrameDilation σ t⁻¹ f.val, f.property.dilation hσ (inv_pos.mpr ht)⟩
  left_inv f := Subtype.ext (dilation_cancel σ ht f.val)
  right_inv f := Subtype.ext (by simpa only [inv_inv] using dilation_cancel σ (inv_pos.mpr ht) f.val)

theorem frameWignerCovariant_dilation (t : ℝ) (ht : 0 < t) :
    FrameWignerCovariant b σ a (frameWignerDilation b σ a hσ t ht) (framePhaseScale t ht) := by
  rintro f ⟨x,y⟩
  change ‖phaseWigner μ₀ P (adelicFrameDilation σ t f.val) (frameStretch t⁻¹ x) (frameStretch t y)‖ = _
  rw [phaseWigner_dilation b σ a hσ f.val ht]
  simp [smul_inv_smul₀ ht.ne',inv_smul_smul₀ ht.ne']

variable (u : Dual ℝ (ℝ ⊗[ℚ] B)) (v : Dual (FiniteAdeles ℚ) (FiniteAdeles ℚ ⊗[ℚ] B))

omit [IsSimpleRing B] [Module.Finite ℚ B] in
private theorem modulation_cancel (f : Z → ℂ) :
    adelicFrameModulation σ a (-u) (-v) (adelicFrameModulation σ a u v f) = f := by
  rw [← adelicFrameModulation_add,neg_add_cancel,neg_add_cancel]
  funext x
  have he : adelicCharacter ℚ (0,0) = 1 := (adelicCharacter ℚ).map_zero_eq_one
  simp [adelicFrameModulation,he]

/-- Modulation with its real parameter in radians. -/
def frameWignerModulation (u : Dual ℝ A) (v : Dual Af Bf) : G where
  toFun f := ⟨adelicFrameModulation σ a u v f.val, f.property.modulation u v⟩
  invFun f := ⟨adelicFrameModulation σ a (-u) (-v) f.val, f.property.modulation (-u) (-v)⟩
  left_inv f := Subtype.ext (modulation_cancel σ a u v f.val)
  right_inv f := Subtype.ext (by simpa only [neg_neg] using modulation_cancel σ a (-u) (-v) f.val)

theorem frameWignerCovariant_modulation {r : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ)) :
    FrameWignerCovariant b σ a (frameWignerModulation b σ a ((2 * Real.pi) • u) v)
      (framePhaseShear (frameModulationShift σ c u v)) := by
  rintro f ⟨x,y⟩
  change ‖phaseWigner μ₀ P (adelicFrameModulation σ a ((2 * Real.pi) • u) v f.val) x
    (y + frameModulationShift σ c u v x)‖ = _
  rw [phaseWigner_modulation b σ a c u v, add_sub_cancel_right,norm_mul,Circle.norm_coe,one_mul]

end Langlands.Global.WeilSiegel
