import Langlands.Shimura.Unitary.SimilitudePairChart
import Langlands.Representation.Archimedean.RealGKInfinitesimalCharacter
import Mathlib.Algebra.Group.Submonoid.Finite

/-! # The real adjoint action fixes the Harris enveloping centre -/

noncomputable section

open Algebra NumberField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Shimura

open Langlands.Archimedean.InfinitesimalCharacter

attribute [local instance 100] LieRing.ofAssociativeRing

section Conjugation

variable {B : Type*} [Ring B] [Algebra ℂ B]

private def conjugation (b : Bˣ) : B →ₗ⁅ℂ⁆ B where
  toLinearMap := (unitConj b).toLinearMap
  map_lie' := fun {x y} => by
    change unitConj b (x * y - y * x) = unitConj b x * unitConj b y - unitConj b y * unitConj b x
    rw [map_sub, map_mul, map_mul]

private theorem conjugation_mul (b c : Bˣ) :
    conjugation (b * c) = (conjugation b).comp (conjugation c) :=
  LieHom.ext fun x => DFunLike.congr_fun (unitConj_mul b c) x

private def centreFixer (z : UniversalEnvelopingAlgebra ℂ B) : Submonoid Bˣ where
  carrier := { b | envMap (conjugation b) z = z }
  one_mem' := by
    have h : conjugation (1 : Bˣ) = LieHom.id := LieHom.ext fun x =>
      DFunLike.congr_fun unitConj_one x
    change envMap (conjugation (1 : Bˣ)) z = z
    rw [h, envMap_id, AlgHom.id_apply]
  mul_mem' {b c} hb hc := by
    change envMap (conjugation b) z = z at hb
    change envMap (conjugation c) z = z at hc
    change envMap (conjugation (b * c)) z = z
    rw [conjugation_mul, envMap_comp, AlgHom.comp_apply, hc, hb]

private theorem rescaling_mem_centreFixer {e : B} (he : e * e = e) {c : ℂ} (hc : c ≠ 0)
    (b : Bˣ) (hb : (b : B) = 1 + (c - 1) • e)
    {z : UniversalEnvelopingAlgebra ℂ B} (hz : z ∈ Subalgebra.center ℂ _) :
    b ∈ centreFixer z := by
  change envMap (conjugation b) z = z
  have hbi : (↑(b⁻¹) : B) = 1 + (c⁻¹ - 1) • e := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hb]
    exact idempotent_unit_mul he hc
  let f := 1 - e
  have hef : e * f = 0 := by simp [f, mul_sub, he]
  have hfe : f * e = 0 := by simp [f, sub_mul, he]
  have hbe : (b : B) * e = c • e := by rw [hb, add_mul, smul_mul_assoc, he, one_mul]; module
  have heb : e * (↑(b⁻¹) : B) = c⁻¹ • e := by
    rw [hbi, mul_add, mul_smul_comm, he, mul_one]; module
  have hbf : (b : B) * f = f := by simp [hb, add_mul, hef]
  have hfb : f * (↑(b⁻¹) : B) = f := by simp [hbi, mul_add, hfe]
  refine envMap_fixes_center (e := e) hc (fun x => ?_) hz
  have corner (p q : B) (i j : ℤ) (hp : e * p = (i : ℂ) • p)
      (hq : q * e = (j : ℂ) • q) (hl : (b : B) * p = c ^ i • p)
      (hr : q * (↑(b⁻¹) : B) = c ^ (-j) • q) :
      p * x * q ∈ lieWeight e (conjugation b) c (i - j) := by
    constructor
    · change e * (p * x * q) - (p * x * q) * e = ((i - j : ℤ) : ℂ) • (p * x * q)
      rw [show e * (p * x * q) = (e * p) * x * q by simp [mul_assoc],
        mul_assoc (p * x) q e, hp, hq, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        Int.cast_sub, sub_smul]
    · change (b : B) * (p * x * q) * (↑(b⁻¹) : B) = c ^ (i - j) • (p * x * q)
      rw [show (b : B) * (p * x * q) * (↑(b⁻¹) : B) =
        ((b : B) * p) * x * (q * (↑(b⁻¹) : B)) by simp [mul_assoc], hl, hr,
        smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, sub_eq_add_neg, zpow_add₀ hc]
  have h₁ := Submodule.mem_iSup_of_mem (1 - 1 : ℤ)
    (corner e e 1 1 (by simpa using he) (by simpa using he)
      (by simpa using hbe) (by simpa using heb))
  have h₂ := Submodule.mem_iSup_of_mem (1 - 0 : ℤ)
    (corner e f 1 0 (by simpa using he) (by simpa using hfe)
      (by simpa using hbe) (by simpa using hfb))
  have h₃ := Submodule.mem_iSup_of_mem (0 - 1 : ℤ)
    (corner f e 0 1 (by simpa using hef) (by simpa using he)
      (by simpa using hbf) (by simpa using heb))
  have h₄ := Submodule.mem_iSup_of_mem (0 - 0 : ℤ)
    (corner f f 0 0 (by simpa using hef) (by simpa using hfe)
      (by simpa using hbf) (by simpa using hfb))
  have hx : e * x * e + e * x * f + (f * x * e + f * x * f) = x := by
    simp only [← mul_add, show e + f = 1 by simp [f], mul_one]
    rw [← add_mul, show e + f = 1 by simp [f], one_mul]
  exact hx ▸ Submodule.add_mem _ (Submodule.add_mem _ h₁ h₂) (Submodule.add_mem _ h₃ h₄)

end Conjugation

section Product

variable {I : Type*} [Finite I] [DecidableEq I] {n : ℕ}

local notation "H" => HarrisLieAlgebra n I
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private def insertUnit (i : I) : Mˣ →* Hˣ :=
  (Units.map (MonoidHom.inr ℂ (I → M))).comp
    (MulEquiv.piUnits.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : I => Mˣ) i))

omit [Finite I] in
private theorem insertUnit_rescaling (i : I) (e : M) (c : ℂ) (b : Mˣ)
    (hb : (b : M) = 1 + (c - 1) • e) :
    (insertUnit i b : H) = 1 + (c - 1) • HarrisLieAlgebra.mk 0 (Pi.single i e) := by
  apply HarrisLieAlgebra.ext
  · change (1 : ℂ) = 1 + (c - 1) • 0
    simp
  · funext j
    change (↑((Pi.mulSingle i b : I → Mˣ) j) : M) =
      1 + (c - 1) • (Pi.single i e : I → M) j
    by_cases hj : j = i
    · subst j
      rwa [Pi.mulSingle_eq_same, Pi.single_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hj, Pi.single_eq_of_ne hj, smul_zero, add_zero, Units.val_one]

omit [Finite I] in
private theorem insertUnit_mem_centreFixer (i : I) (b : Mˣ)
    (z : UniversalEnvelopingAlgebra ℂ H) (hz : z ∈ Subalgebra.center ℂ _) :
    insertUnit i b ∈ centreFixer z := by
  let good (a : M) : Prop := ∀ b : Mˣ, (b : M) = a → insertUnit i b ∈ centreFixer z
  have hone : good 1 := fun b hb => by
    rw [show b = 1 from Units.ext hb, map_one]
    exact (centreFixer z).one_mem
  have hmul {a a' : M} (ha : a.det ≠ 0) (h : good a) (h' : good a') : good (a * a') := by
    intro b hb
    obtain ⟨d, hd⟩ : IsUnit a := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ha)
    have hb' : (↑(d⁻¹ * b) : M) = a' := by rw [Units.val_mul, hb, ← hd, Units.inv_mul_cancel_left]
    simpa only [← map_mul, mul_inv_cancel_left] using (centreFixer z).mul_mem (h d hd) (h' _ hb')
  have hscale {e : M} (he : e * e = e) {c : ℂ} (hc : c ≠ 0) : good (1 + (c - 1) • e) := by
    intro b hb
    refine rescaling_mem_centreFixer (e := HarrisLieAlgebra.mk 0 (Pi.single i e)) ?_
      hc (insertUnit i b) (insertUnit_rescaling i e c b hb) hz
    apply HarrisLieAlgebra.ext
    · exact zero_mul (0 : ℂ)
    · change (Pi.single i e : I → M) * (Pi.single i e : I → M) = (Pi.single i e : I → M)
      rw [← Pi.single_mul, he]
  have hdiag (d : Fin n → ℂ) (hd : ∀ j, d j ≠ 0) : good (Matrix.diagonal d) := by
    have hpart (s : Finset (Fin n)) : good (Matrix.diagonal fun j => if j ∈ s then d j else 1) := by
      induction s using Finset.induction_on with
      | empty => simpa [Matrix.diagonal_one] using hone
      | insert j s hjs ih =>
        have hsingle : Matrix.diagonal (fun k => if k = j then d j else 1) =
            1 + (d j - 1) • Matrix.single j j 1 := by
          ext a b
          by_cases hab : a = b
          · subst b
            by_cases haj : a = j
            · subst a
              simp
            · simp [haj, Ne.symm haj]
          · have h : ¬(j = a ∧ j = b) := fun h => hab (h.1.symm.trans h.2)
            simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab, h]
        have hsplit : (Matrix.diagonal fun k => if k ∈ insert j s then d k else 1) =
            (Matrix.diagonal fun k => if k ∈ s then d k else 1) *
              (1 + (d j - 1) • Matrix.single j j 1) := by
          rw [← hsingle, Matrix.diagonal_mul_diagonal]
          congr 1
          funext k
          by_cases hkj : k = j
          · subst k
            simp [hjs]
          · simp [hkj]
        rw [hsplit]
        refine hmul ?_ ih (hscale (by simp) (hd j))
        rw [Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr fun k _ => by split_ifs <;> simp [hd]
    simpa using hpart Finset.univ
  have htrans (t : Matrix.TransvectionStruct (Fin n) ℂ) : good t.toMatrix := by
    obtain ⟨j, k, hjk, a⟩ := t
    let e : M := Matrix.single k k 1
    let f : M := Matrix.single j k 1
    have he : e * e = e := by simp [e]
    have hef : e * f = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm _
    have hfe : f * e = f := by simp [e, f]
    have hff : f * f = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm _
    let q := e - (a / 2) • f
    have hq : q * q = q := by
      simp only [q, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, he, hef, hfe, hff, smul_zero]
      module
    have hsplit : Matrix.TransvectionStruct.toMatrix ⟨j, k, hjk, a⟩ =
        (1 + ((-1 : ℂ) - 1) • e) * (1 + ((-1 : ℂ) - 1) • q) := by
      rw [Matrix.TransvectionStruct.toMatrix_mk, Matrix.transvection,
        show Matrix.single j k a = a • f by simp [f, Matrix.smul_single]]
      simp only [q, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_sub,
        smul_sub, he, hef, smul_zero]
      module
    rw [hsplit]
    exact hmul (Matrix.isUnit_det_of_right_inverse (idempotent_unit_mul he (by norm_num))).ne_zero
      (hscale he (by norm_num)) (hscale hq (by norm_num))
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp b.isUnit
  exact Matrix.diagonal_transvection_induction_of_det_ne_zero good (b : M) hd.ne_zero
    (fun d hd => hdiag d fun j => by
      rw [Matrix.det_diagonal] at hd
      exact Finset.prod_ne_zero_iff.mp hd j (Finset.mem_univ _))
    htrans (fun _ _ hA _ hAf hBf => hmul hA hAf hBf) b rfl

private theorem matrixUnit_mem_centreFixer (b : (I → M)ˣ)
    (z : UniversalEnvelopingAlgebra ℂ H) (hz : z ∈ Subalgebra.center ℂ _) :
    Units.map (MonoidHom.inr ℂ (I → M)) b ∈ centreFixer z := by
  let f : (I → Mˣ) →* Hˣ :=
    (Units.map (MonoidHom.inr ℂ (I → M))).comp MulEquiv.piUnits.symm.toMonoidHom
  change MulEquiv.piUnits b ∈ (centreFixer z).comap f
  exact Submonoid.pi_mem_of_mulSingle_mem _ fun i => insertUnit_mem_centreFixer i _ z hz

end Product

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

open scoped Classical

include C in
/-- The adjoint action of every real point of the Harris similitude group fixes each element
of the centre of its complex universal enveloping algebra. -/
theorem CentralSimpleUnitaryData.envelopingAdjoint_eq_of_mem_centre
    (g : D.rationalInvolution.Points ℝ) (z : D.EnvelopingAlgebra)
    (hz : z ∈ Subalgebra.center ℂ D.EnvelopingAlgebra) : D.envelopingAdjoint g z = z := by
  let e := D.complexLieChartEquiv C
  let f := UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp e.toLieHom)
  let f' := UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp e.symm.toLieHom)
  have hl : f'.comp f = AlgHom.id ℂ _ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    exact LieHom.ext fun x => by simp [f, f']
  have hr : f.comp f' = AlgHom.id ℂ _ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    exact LieHom.ext fun x => by simp [f, f']
  let s := C.realSimilitudesEquiv D.totallyRealBasis g
  let b := harrisLieUnit n (E →+* ℝ) C.distinguished s
  have hcomm : f.comp (D.envelopingAdjoint g) = (envMap (conjugation b)).comp f := by
    apply UniversalEnvelopingAlgebra.hom_ext
    refine LieHom.ext fun x => ?_
    change f (D.envelopingAdjoint g (UniversalEnvelopingAlgebra.ι ℂ x)) =
      envMap (conjugation b) (f (UniversalEnvelopingAlgebra.ι ℂ x))
    simp only [CentralSimpleUnitaryData.envelopingAdjoint_ι, f,
      UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, envMap_ι]
    change (UniversalEnvelopingAlgebra.ι ℂ) ((D.complexLieChartEquiv C) (D.complexAdjoint g x)) =
      (UniversalEnvelopingAlgebra.ι ℂ) ((conjugation b) ((D.complexLieChartEquiv C) x))
    rw [D.complexLieChartEquiv_complexAdjoint C g x, harrisAd_apply]
    rfl
  have hzf : f z ∈ Subalgebra.center ℂ _ := by
    apply Subalgebra.mem_center_iff.mpr
    intro a
    have ha : f (f' a) = a := DFunLike.congr_fun hr a
    rw [← ha, ← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hz (f' a)]
  have hfix : envMap (conjugation b) (f z) = f z :=
    matrixUnit_mem_centreFixer s.val.1 (f z) hzf
  have h := DFunLike.congr_fun hcomm z
  change f (D.envelopingAdjoint g z) = envMap (conjugation b) (f z) at h
  have hf : Function.Injective f := fun x y hxy => by
    have H := congrArg f' hxy
    change (f'.comp f) x = (f'.comp f) y at H
    simpa only [hl, AlgHom.id_apply] using H
  exact hf (h.trans hfix)

end Langlands.Shimura
