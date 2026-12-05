import Langlands.Shimura.PEL.HarrisCentralForm
import Langlands.Shimura.PEL.HarrisPositiveLevels
import Langlands.Shimura.PEL.HarrisDomainHodge
import Langlands.Shimura.PEL.HarrisRegularPeriodTransport
import Langlands.Shimura.PEL.RegularFormFrames

/-! # Central references for regular Harris period classes -/

noncomputable section

open NumberField _root_.Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL

open Global

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [IsScalarTower ℚ E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] A)
local notation "σr" => D.rationalInvolution.baseChange ℝ
local notation "σf" => D.rationalInvolution.baseChange Af
local notation "ψ" => D.harrisHodgePELFormBaseChange C ℝ
set_option quotPrecheck false in
local notation "h₀" => (D.realPositiveKottwitzHom C).val
set_option quotPrecheck false in
local notation "J₀" => (h₀).hom Complex.I
local notation "Gℝ" => HarrisRealGroup n (E →+* ℝ) C.distinguished
set_option quotPrecheck false in
local notation "νℝ" => (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).multiplier

/-- Central data for one representative of an actual regular form class. -/
structure HarrisPeriodReference where
  form : LocallyStandardRegularForm σ
  rationalCentral (u : Aˣ) : Commute form.unit u
  realRoot : Bˣ
  realRoot_central (x : B) : Commute (realRoot : B) x
  realRoot_norm : realRoot * (σr).units realRoot = regularUnitDiagonal ℝ form.unit
  frame : AlgebraInvolution.RegularFormFrame σf (regularUnitDiagonal Af form.unit)
  frame_central (u : Bfˣ) : Commute frame.val u

namespace HarrisPeriodReference

/-- The standard form has the identity reference at both places. -/
def standard : HarrisPeriodReference D where
  form := LocallyStandardRegularForm.standard σ
  rationalCentral g := Commute.one_left g
  realRoot := 1
  realRoot_central x := Commute.one_left x
  realRoot_norm := by simp [LocallyStandardRegularForm.standard]
  frame := ⟨1, 1, by simp [LocallyStandardRegularForm.standard]⟩
  frame_central u := Commute.one_left u

/-- The central forms with the stated adelic norm class admit central
reference units in both the real and finite-adelic comparisons. -/
theorem exists_of_center (a : HarrisLocallyStandardCenter (E := E) (F := F)) :
    ∃ r : HarrisPeriodReference D, r.form = harrisCentralForm D a := by
  obtain ⟨b, hb, hbc, hbb⟩ := exists_harrisRealCentralSquareRoot D a.val a.property.1
  obtain ⟨c, g, hg, hgc⟩ := exists_harrisFiniteCentralFactor D a
  let s := harrisCentralForm D a
  have hr : b * (σr).units b = regularUnitDiagonal ℝ s.unit := Units.ext (by
    change (b : B) * σr (b : B) = (1 : ℝ) ⊗ₜ[ℚ] algebraMap E A (a.val : E)
    rw [hb, hbb])
  have hf : regularUnitDiagonal Af s.unit = AlgebraInvolution.scalarUnits c * g * (σf).units g :=
    Units.ext hg
  let ref : AlgebraInvolution.RegularFormFrame σf (regularUnitDiagonal Af s.unit) :=
    ⟨g⁻¹, c, by
      rw [hf, (σf).units_inv]
      calc
        _ = (g⁻¹ * AlgebraInvolution.scalarUnits c) * g *
            ((σf).units g * ((σf).units g)⁻¹) := by simp only [mul_assoc]
        _ = _ := by rw [← (AlgebraInvolution.scalarUnits_commute c g⁻¹).eq]; group⟩
  refine ⟨⟨s, ?_, b, hbc, hr, ref, ?_⟩, rfl⟩
  · intro u
    exact Units.ext (Algebra.commutes (a.val : E) (u : A))
  · intro u
    exact Units.ext ((hgc (u : Bf)).symm.units_inv_right.symm.eq)

/-- The arithmetic classification gives a central reference in every class. -/
theorem exists_in_class (harith : HarrisFormArithmeticStatement D) (q : HarrisRegularFormClasses D) :
    ∃ r : HarrisPeriodReference D, LocallyStandardRegularForm.classOf σ r.form = q := by
  rcases Nat.even_or_odd n with hn | hn
  · exact ⟨standard D, (harith.2.1 hn).elim _ _⟩
  obtain ⟨make, hmake, hsurj, _⟩ := harith.2.2 hn
  obtain ⟨a, ha⟩ := hsurj q
  obtain ⟨r, hr⟩ := exists_of_center D a
  have hu : r.form.unit = (make a).unit := by
    rw [hr]
    exact Units.ext ((hmake a).symm)
  have hform : r.form = make a := by
    generalize h₁ : r.form = x at hu ⊢
    generalize h₂ : make a = y at hu ⊢
    cases x
    cases y
    cases hu
    rfl
  exact ⟨r, hform.symm ▸ ha⟩

/-- Choose one common central reference for the levels of the tower. -/
def chosen (harith : HarrisFormArithmeticStatement D) (q : HarrisRegularFormClasses D) :
    HarrisPeriodReference D :=
  (exists_in_class D harith q).choose

@[simp] theorem classOf_chosen (harith : HarrisFormArithmeticStatement D) (q : HarrisRegularFormClasses D) :
    LocallyStandardRegularForm.classOf σ (chosen D harith q).form = q :=
  (exists_in_class D harith q).choose_spec

private def standardHodge : HarrisRegularHodge D C (1 : Aˣ) where
  hom := (h₀).hom
  bilinear x y := by
    simp only [harrisRealTwist, regularFormTwist_apply, map_one, Units.val_one, mul_one]
    have hJ : (σr) ((h₀).hom Complex.I) = (h₀).hom (-Complex.I) := by
      simpa only [Complex.star_def, Complex.conj_I] using (h₀).star_compatible Complex.I
    rw [D.harrisHodgePELFormBaseChange_right C ℝ, mul_assoc, hJ, ← map_mul, mul_neg,
      Complex.I_mul_I, neg_neg, map_one, mul_one]
  positive x hx := by
    simpa only [harrisRealTwist, regularFormTwist_apply, map_one, Units.val_one, mul_one,
      D.harrisHodgePELPolarizationForm_apply, D.kottwitzPELHom_apply] using
        D.harrisHodgePELPolarizationForm_pos C x hx
  determinant _ := rfl

variable (r : HarrisPeriodReference D)

/-- A positive domain point has the polarized Hodge structure of the
chosen central representative. -/
def hodgeOfDomain (p : C.PositiveDomain) : HarrisRegularHodge D C r.form.unit := by
  classical
  let g : Gℝ := p.property.choose
  let v := (C.realSimilitudesEquiv D.totallyRealBasis).symm g
  let c := (σr).multiplier v
  have hc : 0 < (c : ℝ) := by
    change 0 < ((σr).multiplier v : ℝ)
    rw [← C.realSimilitudesEquiv_multiplier D.totallyRealBasis, MulEquiv.apply_symm_apply]
    exact p.property.choose_spec.1
  have hv : v.1.1 * (σr).units v.1.1 = AlgebraInvolution.scalarUnits c :=
    ((σr).mem_similitudes_iff_units _).mp v.property
  let q := r.realRoot * v.1.1
  have hq : q * regularUnitDiagonal ℝ (1 : Aˣ) * (σr).units q =
      regularUnitDiagonal ℝ r.form.unit * AlgebraInvolution.scalarUnits c := by
    rw [map_one, mul_one, (σr).units_mul]
    calc
      _ = r.realRoot * (v.1.1 * (σr).units v.1.1) * (σr).units r.realRoot := by simp only [q, mul_assoc]
      _ = (r.realRoot * (σr).units r.realRoot) * AlgebraInvolution.scalarUnits c := by
        rw [hv, mul_assoc, (AlgebraInvolution.scalarUnits_commute c ((σr).units r.realRoot)).eq, ← mul_assoc]
      _ = _ := by rw [r.realRoot_norm]
  exact transportRegularHarrisHodgeReal D C (standardHodge D C) q c hc hq

/-- The complex structure of the transported Hodge data is evaluation on
the actual quotient by the compact centralizer. -/
theorem hodgeOfDomain_I (p : C.PositiveDomain) :
    (hodgeOfDomain D C r p).hom Complex.I = D.domainKottwitzI C p.val := by
  classical
  let g : Gℝ := p.property.choose
  let v := (C.realSimilitudesEquiv D.totallyRealBasis).symm g
  let a := (v.1.1 : B) * J₀ * (↑v.1.1⁻¹ : B)
  change ((r.realRoot * v.1.1 : Bˣ) : B) * J₀ *
    (↑(r.realRoot * v.1.1)⁻¹ : B) = D.domainKottwitzI C p.val
  calc
    _ = (r.realRoot : B) * a * (↑r.realRoot⁻¹ : B) := by
      simp only [a, Units.val_mul, mul_inv_rev, mul_assoc]
    _ = a := by rw [(r.realRoot_central a).eq, Units.mul_inv_cancel_right]
    _ = D.domainKottwitzI C (QuotientGroup.mk g) := (D.domainKottwitzI_mk C g).symm
    _ = _ := congrArg (D.domainKottwitzI C) p.property.choose_spec.2

private theorem hodge_eq_of_I (H K : HarrisRegularHodge D C r.form.unit)
    (he : H.hom Complex.I = K.hom Complex.I) : H = K := by
  have h : H.hom = K.hom := Complex.algHom_ext he
  cases H
  cases K
  cases h
  rfl

/-- Hodge structures on the chosen central form correspond to the positive
part of the actual Harris domain. -/
def hodgeDomainEquiv (hreal : HarrisRealHodgeComparisonStatement D C) :
    HarrisRegularHodge D C r.form.unit ≃ C.PositiveDomain := by
  classical
  refine (Equiv.ofBijective (hodgeOfDomain D C r) ⟨?_, ?_⟩).symm
  · intro p q hpq
    apply Subtype.ext
    apply D.domainKottwitzI_injective C
    rw [← hodgeOfDomain_I D C r p, ← hodgeOfDomain_I D C r q, hpq]
  · intro H
    obtain ⟨x, hx, hJ⟩ := hreal r.form.unit r.form.symmetric H
    have hx' : x * (σr).units x = regularUnitDiagonal ℝ r.form.unit := Units.ext hx.symm
    let u := r.realRoot⁻¹ * x
    have hu : u * (σr).units u = 1 := by
      simp only [u]
      rw [(σr).units_mul]
      calc
        _ = r.realRoot⁻¹ * (x * (σr).units x) * (σr).units r.realRoot⁻¹ := by simp only [mul_assoc]
        _ = _ := by rw [hx', ← r.realRoot_norm, (σr).units_inv]; group
    let v : (σr).similitudes := ⟨(u, 1), ((σr).mem_similitudes_iff_units _).mpr (by simpa using hu)⟩
    let g := C.realSimilitudesEquiv D.totallyRealBasis v
    have hg : 0 < (νℝ g : ℝ) := by
      rw [C.realSimilitudesEquiv_multiplier D.totallyRealBasis]
      change (0 : ℝ) < 1
      exact zero_lt_one
    let p : C.PositiveDomain := ⟨QuotientGroup.mk g, g, hg, rfl⟩
    refine ⟨p, hodge_eq_of_I D C r _ _ ?_⟩
    rw [hodgeOfDomain_I, D.domainKottwitzI_mk C]
    change ((C.realSimilitudesEquiv D.totallyRealBasis).symm g).val.1.val * J₀ *
      (↑((C.realSimilitudesEquiv D.totallyRealBasis).symm g).val.1⁻¹ : B) = H.hom Complex.I
    rw [show (C.realSimilitudesEquiv D.totallyRealBasis).symm g = v from MulEquiv.symm_apply_apply _ _]
    change (u : B) * J₀ * (↑u⁻¹ : B) = _
    have he : H.hom Complex.I * (u : B) = (u : B) * J₀ := by
      change H.hom Complex.I * ((↑r.realRoot⁻¹ : B) * (x : B)) =
        ((↑r.realRoot⁻¹ : B) * (x : B)) * J₀
      rw [← mul_assoc, (r.realRoot_central (H.hom Complex.I)).symm.units_inv_right.eq,
        mul_assoc, hJ, ← mul_assoc]
    rw [← he, Units.mul_inv_cancel_right]

@[simp] theorem hodgeDomainEquiv_I (hreal : HarrisRealHodgeComparisonStatement D C)
    (H : HarrisRegularHodge D C r.form.unit) :
    D.domainKottwitzI C (hodgeDomainEquiv D C r hreal H).val = H.hom Complex.I := by
  rw [← hodgeOfDomain_I D C r]
  exact congrArg (fun K : HarrisRegularHodge D C r.form.unit => K.hom Complex.I)
    ((hodgeDomainEquiv D C r hreal).symm_apply_apply H)

end HarrisPeriodReference
end Langlands.Shimura.PEL
