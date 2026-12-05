import Langlands.Shimura.PEL.HarrisCentralPeriods
import Mathlib.RingTheory.Flat.Basic

/-! # The regular Harris period quotient and the original level spaces -/

noncomputable section

open CategoryTheory NumberField _root_.Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisRegularPeriod

open Global HarrisSignatureCharts
open AlgebraInvolution.RegularFormFrame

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
set_option quotPrecheck false in
local notation "σf" => (σ).baseChange Af
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
set_option quotPrecheck false in
local notation "ρ" => (σf).underlyingUnit
local notation "Γ" => positiveRationalSubgroup D
set_option quotPrecheck false in
local notation "ι" => (σ).finiteAdelicDiagonal
set_option quotPrecheck false in
local notation "ι₊" => (ι).comp (positiveRationalSubgroup D).subtype
local notation "I" => HarrisRegularFormClasses D
local notation "X" => HarrisRegularPeriod D C
local notation "Form" => LocallyStandardRegularForm σ
local notation "cf" => LocallyStandardRegularForm.classOf σ

variable (harith : HarrisFormArithmeticStatement D)
  (hreal : HarrisRealHodgeComparisonStatement D C)

local notation "ref" => HarrisPeriodReference.chosen D harith

include D in
private theorem leftScalarEmbedding_injective : Function.Injective (algebraMap Af Bf) := by
  have : IsSimpleRing A := D.simple
  have : Module.Free ℚ Af := Module.Free.of_divisionRing ℚ Af
  have : Module.Flat ℚ Af := Module.Flat.of_free
  intro x y hxy
  apply Algebra.TensorProduct.includeLeft_injective (S := Af) (algebraMap ℚ A).injective
  simpa only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply] using hxy

/-- The locally standard rational form class is independent of the chosen
Hodge and finite frame representatives. -/
def formClass (K : Subgroup Gf) : Classes D C K → I :=
  Quotient.lift (fun x : X => cf x.form) (fun x y h => by
    obtain ⟨g, c, _, hc, _, he, _, _⟩ :=
      (classOf_eq_iff D C K x y).mp (Quotient.sound h)
    exact (LocallyStandardRegularForm.classOf_eq_iff σ _ _).mpr ⟨g, c, hc, congrArg Units.val he⟩)

private theorem centralCongruence (r : HarrisPeriodReference D) (g : Aˣ) (c : ℚˣ) :
    g * r.form.unit * (σ).units g = r.form.unit * AlgebraInvolution.scalarUnits c ↔
      g * (σ).units g = AlgebraInvolution.scalarUnits c := by
  rw [← (r.rationalCentral g).eq, mul_assoc, mul_right_inj]

private def periodRepresentative (i : I) (p : C.PositiveDomain × Gf) : X where
  form := (ref i).form
  hodge := HarrisPeriodReference.hodgeOfDomain D C (ref i) p.1
  frame := (ofSimilitude (ref i).frame p.2).val
  frame_similitude := (ofSimilitude (ref i).frame p.2).property

private theorem periodRepresentative_rel (K : Subgroup Gf) (i : I)
    (p q : C.PositiveDomain × Gf) (g : Γ) (k : Gf) (hk : k ∈ K)
    (hX : q.1 = g • p.1) (hG : q.2 = ι₊ g * p.2 * k) :
    classOf D C K (periodRepresentative D C harith i p) =
      classOf D C K (periodRepresentative D C harith i q) := by
  let a := (σ).underlyingUnit g.val
  let c := (σ).multiplier g.val
  have hg : a * (σ).units a = AlgebraInvolution.scalarUnits c :=
    ((σ).mem_similitudes_iff_units _).mp g.val.property
  refine (classOf_eq_iff D C K _ _).mpr ⟨a, c, k⁻¹, g.property, K.inv_mem hk,
    (centralCongruence D (ref i) a c).mpr hg, ?_, ?_⟩
  · change (HarrisPeriodReference.hodgeOfDomain D C (ref i) q.1).hom Complex.I = _
    rw [HarrisPeriodReference.hodgeOfDomain_I, hX]
    change D.domainKottwitzI C (g.val • p.1.val) = _
    rw [D.domainKottwitzI_smul C]
    change _ = _ * (HarrisPeriodReference.hodgeOfDomain D C (ref i) p.1).hom Complex.I * _
    rw [HarrisPeriodReference.hodgeOfDomain_I]
    rfl
  · change (ofSimilitude (ref i).frame q.2).val =
      ρ k⁻¹ * (ofSimilitude (ref i).frame p.2).val * (regularUnitDiagonal Af a)⁻¹
    rw [hG, ofSimilitude_val, ofSimilitude_val, map_inv, map_mul, map_mul, mul_inv_rev, mul_inv_rev]
    have he : ρ (ι₊ g) = regularUnitDiagonal Af a := rfl
    rw [he]
    simp only [mul_assoc, ((ref i).frame_central (regularUnitDiagonal Af a)⁻¹).eq.symm]

/-- The positive level coordinate and its form class give a period class
using the same central reference at every level. -/
def periodOfPositiveLevel (K : Subgroup Gf) : I × C.PositiveLevelSpace D K → Classes D C K :=
  fun p => Quotient.lift (fun z => classOf D C K (periodRepresentative D C harith p.1 z))
    (fun z w h => by
      obtain ⟨g, k, hk, hX, hG⟩ := h
      exact periodRepresentative_rel D C harith K p.1 z w g k hk hX hG) p.2

private theorem periodOfPositiveLevel_injective (K : Subgroup Gf) :
    Function.Injective (periodOfPositiveLevel D C harith K) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ h
  have he : i = j := by
    have h' := congrArg (formClass D C K) h
    obtain ⟨p, rfl⟩ := Quotient.exists_rep p
    obtain ⟨q, rfl⟩ := Quotient.exists_rep q
    change cf (ref i).form = cf (ref j).form at h'
    simpa only [HarrisPeriodReference.classOf_chosen] using h'
  subst j
  congr 1
  obtain ⟨p, rfl⟩ := Quotient.exists_rep p
  obtain ⟨q, rfl⟩ := Quotient.exists_rep q
  change classOf D C K (periodRepresentative D C harith i p) =
    classOf D C K (periodRepresentative D C harith i q) at h
  obtain ⟨a, c, k, hc, hk, hform, hX, hG⟩ := (classOf_eq_iff D C K _ _).mp h
  let g : Γ := ⟨⟨(a, c), ((σ).mem_similitudes_iff_units _).mpr
    ((centralCongruence D (ref i) a c).mp hform)⟩, hc⟩
  apply (LevelSpace.mk_eq_mk K p q).mpr
  refine ⟨g, k⁻¹, K.inv_mem hk, ?_, ?_⟩
  · apply Subtype.ext
    apply D.domainKottwitzI_injective C
    change D.domainKottwitzI C q.1.val = D.domainKottwitzI C (g.val • p.1.val)
    rw [D.domainKottwitzI_smul C, ← HarrisPeriodReference.hodgeOfDomain_I D C (ref i) q.1,
      ← HarrisPeriodReference.hodgeOfDomain_I D C (ref i) p.1]
    exact hX
  · let e := similitudeEquiv (leftScalarEmbedding_injective D) (ref i).frame
    have hh := toSimilitude_eq_of_frame_eq (leftScalarEmbedding_injective D) (ref i).frame
      (ofSimilitude (ref i).frame p.2) (ofSimilitude (ref i).frame q.2)
      (ι₊ g) k ((ref i).frame_central _) hG
    change (show Gf from e (e.symm q.2)) = ι₊ g * (show Gf from e (e.symm p.2)) * k⁻¹ at hh
    simpa only [e.apply_symm_apply] using hh

include hreal in
private theorem periodOfPositiveLevel_surjective (K : Subgroup Gf) :
    Function.Surjective (periodOfPositiveLevel D C harith K) := by
  intro z
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  let i := cf x.form
  have hi : cf x.form = cf (ref i).form := (HarrisPeriodReference.classOf_chosen D harith i).symm
  obtain ⟨a, c, hc, he⟩ := (LocallyStandardRegularForm.classOf_eq_iff σ _ _).mp hi
  let y := transport D C x (ref i).form a c hc (Units.ext he)
  let e := similitudeEquiv (leftScalarEmbedding_injective D) (ref i).frame
  let f : AlgebraInvolution.RegularFormFrame σf (regularUnitDiagonal Af (ref i).form.unit) :=
    ⟨y.frame, y.frame_similitude⟩
  let p : C.PositiveDomain := HarrisPeriodReference.hodgeDomainEquiv D C (ref i) hreal y.hodge
  let q := e f
  refine ⟨(i, LevelSpace.mk K (p, q)), ?_⟩
  change classOf D C K (periodRepresentative D C harith i (p, q)) = classOf D C K x
  rw [← classOf_transport D C K x (ref i).form a c hc (Units.ext he)]
  apply (classOf_eq_iff D C K _ _).mpr
  have hp := (HarrisPeriodReference.hodgeDomainEquiv D C (ref i) hreal).symm_apply_apply y.hodge
  have hq := e.symm_apply_apply f
  refine ⟨1, 1, 1, zero_lt_one, K.one_mem, ?_, ?_, ?_⟩
  · change 1 * (ref i).form.unit * (σ).units 1 = (ref i).form.unit * AlgebraInvolution.scalarUnits 1
    simp
  · change y.hodge.hom Complex.I =
      (regularUnitDiagonal ℝ (1 : Aˣ) : B) *
        (HarrisPeriodReference.hodgeOfDomain D C (ref i) p).hom Complex.I *
        (↑(regularUnitDiagonal ℝ (1 : Aˣ))⁻¹ : B)
    simp only [map_one, inv_one, Units.val_one, one_mul, mul_one]
    exact (congrArg (fun H : HarrisRegularHodge D C (ref i).form.unit => H.hom Complex.I) hp).symm
  · change y.frame = ρ 1 * (ofSimilitude (ref i).frame (e f)).val * (regularUnitDiagonal Af 1)⁻¹
    simp only [map_one, inv_one, one_mul, mul_one]
    exact (congrArg Subtype.val hq).symm

/-- Regular Harris periods give the product of the rational form index
with the actual Harris level space. -/
def periodLevelEquiv (K : CompactOpenLevel Gf) :
    Classes D C K.subgroup ≃ I × C.tower.obj K :=
  (Equiv.ofBijective (periodOfPositiveLevel D C harith K.subgroup)
    ⟨periodOfPositiveLevel_injective D C harith K.subgroup,
      periodOfPositiveLevel_surjective D C harith hreal K.subgroup⟩).symm.trans
    (Equiv.prodCongr (Equiv.refl I) (C.positiveLevelHomeomorph D K.subgroup harith).toEquiv)

private theorem eq_of_data_eq {x y : X} (hform : x.form = y.form)
    (hhodge : HEq x.hodge y.hodge) (hframe : x.frame = y.frame) : x = y := by
  cases x
  cases y
  cases hform
  cases hhodge
  cases hframe
  rfl

include harith in
private theorem periodOfPositiveLevel_translate {K L : CompactOpenLevel Gf} (f : K ⟶ L)
    (p : I × C.PositiveLevelSpace D K.subgroup) :
    periodOfPositiveLevel D C harith L.subgroup
      (p.1, LevelSpace.translate f.element f.respects p.2) =
        translate D C f (periodOfPositiveLevel D C harith K.subgroup p) := by
  obtain ⟨p, q⟩ := p
  obtain ⟨q, rfl⟩ := Quotient.exists_rep q
  change classOf D C L.subgroup (periodRepresentative D C harith p (q.1, q.2 * f.element)) =
    classOf D C L.subgroup (translateFrame D C f.element⁻¹ (periodRepresentative D C harith p q))
  apply congrArg (classOf D C L.subgroup)
  have he : (ofSimilitude (ref p).frame (q.2 * f.element)).val =
      ρ f.element⁻¹ * (ofSimilitude (ref p).frame q.2).val := by
    simp only [ofSimilitude_val, map_mul, map_inv, mul_inv_rev, mul_assoc]
  exact eq_of_data_eq D C rfl (HEq.rfl) he

include harith hreal in
/-- The comparison has the original action of each transporter, with a
common form index at all levels. -/
theorem periodLevelEquiv_translate {K L : CompactOpenLevel Gf} (f : K ⟶ L)
    (z : Classes D C K.subgroup) :
    periodLevelEquiv D C harith hreal L (translate D C f z) =
      Prod.map id (C.tower.map f) (periodLevelEquiv D C harith hreal K z) := by
  obtain ⟨p, rfl⟩ := (Equiv.ofBijective (periodOfPositiveLevel D C harith K.subgroup)
    ⟨periodOfPositiveLevel_injective D C harith K.subgroup,
      periodOfPositiveLevel_surjective D C harith hreal K.subgroup⟩).surjective z
  change periodLevelEquiv D C harith hreal L
      (translate D C f (periodOfPositiveLevel D C harith K.subgroup p)) = _
  rw [← periodOfPositiveLevel_translate D C harith f p]
  simp only [periodLevelEquiv, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  exact Prod.ext rfl (C.positiveLevelMap_translate D f.element f.respects p.2)


/-- The level coordinate of a regular period transported to the chosen
reference form of a class: the domain point of the transported complex
structure and the similitude of the transported finite frame. -/
def transportLevelPoint (K : Subgroup Gf) (x : X) (i : I) (g : Aˣ) (c : ℚˣ)
    (hc : 0 < (c : ℚ))
    (he : g * x.form.unit * (σ).units g = (ref i).form.unit * AlgebraInvolution.scalarUnits c) :
    C.PositiveLevelSpace D K :=
  LevelSpace.mk K
    (HarrisPeriodReference.hodgeDomainEquiv D C (ref i) hreal
        (transport D C x (ref i).form g c hc he).hodge,
      similitudeEquiv (leftScalarEmbedding_injective D) (ref i).frame
        ⟨(transport D C x (ref i).form g c hc he).frame,
          (transport D C x (ref i).form g c hc he).frame_similitude⟩)

/-- The period of the level coordinate of a transported regular period is
the class of the original period. -/
theorem periodOfPositiveLevel_transportLevelPoint (K : Subgroup Gf) (x : X) (i : I) (g : Aˣ)
    (c : ℚˣ) (hc : 0 < (c : ℚ))
    (he : g * x.form.unit * (σ).units g = (ref i).form.unit * AlgebraInvolution.scalarUnits c) :
    periodOfPositiveLevel D C harith K (i, transportLevelPoint D C harith hreal K x i g c hc he) =
      classOf D C K x := by
  let y := transport D C x (ref i).form g c hc he
  let e := similitudeEquiv (leftScalarEmbedding_injective D) (ref i).frame
  let f : AlgebraInvolution.RegularFormFrame σf (regularUnitDiagonal Af (ref i).form.unit) :=
    ⟨y.frame, y.frame_similitude⟩
  let p : C.PositiveDomain := HarrisPeriodReference.hodgeDomainEquiv D C (ref i) hreal y.hodge
  change classOf D C K (periodRepresentative D C harith i (p, e f)) = classOf D C K x
  rw [← classOf_transport D C K x (ref i).form g c hc he]
  apply (classOf_eq_iff D C K _ _).mpr
  have hp := (HarrisPeriodReference.hodgeDomainEquiv D C (ref i) hreal).symm_apply_apply y.hodge
  have hq := e.symm_apply_apply f
  refine ⟨1, 1, 1, zero_lt_one, K.one_mem, ?_, ?_, ?_⟩
  · change 1 * (ref i).form.unit * (σ).units 1 = (ref i).form.unit * AlgebraInvolution.scalarUnits 1
    simp
  · change y.hodge.hom Complex.I =
      (regularUnitDiagonal ℝ (1 : Aˣ) : B) *
        (HarrisPeriodReference.hodgeOfDomain D C (ref i) p).hom Complex.I *
        (↑(regularUnitDiagonal ℝ (1 : Aˣ))⁻¹ : B)
    simp only [map_one, inv_one, Units.val_one, one_mul, mul_one]
    exact (congrArg (fun H : HarrisRegularHodge D C (ref i).form.unit => H.hom Complex.I) hp).symm
  · change y.frame = ρ 1 * (ofSimilitude (ref i).frame (e f)).val * (regularUnitDiagonal Af 1)⁻¹
    simp only [map_one, inv_one, one_mul, mul_one]
    exact (congrArg Subtype.val hq).symm

include harith hreal in
/-- The level coordinates of a period class, computed from any rational
change of basis to the chosen reference form of its form class. -/
theorem periodLevelEquiv_classOf (K : CompactOpenLevel Gf) (x : X) (i : I) (g : Aˣ)
    (c : ℚˣ) (hc : 0 < (c : ℚ))
    (he : g * x.form.unit * (σ).units g = (ref i).form.unit * AlgebraInvolution.scalarUnits c) :
    periodLevelEquiv D C harith hreal K (classOf D C K.subgroup x) =
      (i, C.positiveLevelHomeomorph D K.subgroup harith
        (transportLevelPoint D C harith hreal K.subgroup x i g c hc he)) := by
  rw [← periodOfPositiveLevel_transportLevelPoint D C harith hreal K.subgroup x i g c hc he]
  simp only [periodLevelEquiv, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply,
    Equiv.prodCongr_apply]
  rfl

include harith hreal in
/-- Level coordinates of the regular periods which share the finite frame of
a fixed period and whose twist forms are positive rational multiples of its
twist form. Fix a rational change of basis `g` from the form of the fixed
period to the chosen reference form of its class. Then all these periods have
the same form index and the same finite coordinate, and the complex structure
of the domain coordinate is the conjugate by `g` of the complex structure of
the period. -/
theorem exists_periodLevelEquiv_classOf_of_twist (K : CompactOpenLevel Gf) (x : X) (i : I)
    (g : Aˣ) (c : ℚˣ) (hc : 0 < (c : ℚ))
    (he : g * x.form.unit * (σ).units g = (ref i).form.unit * AlgebraInvolution.scalarUnits c) :
    ∃ Q : Gf, ∀ (y : X) (r : ℚ), 0 < r → y.frame = x.frame →
      (∀ a a' : A, regularFormTwist (D.harrisHodgePELForm C) y.form.unit a a' =
        r * regularFormTwist (D.harrisHodgePELForm C) x.form.unit a a') →
      ∃ p : C.PositiveDomain,
        D.domainKottwitzI C p.val = (regularUnitDiagonal ℝ g : B) * y.hodge.hom Complex.I *
          (↑(regularUnitDiagonal ℝ g)⁻¹ : B) ∧
        periodLevelEquiv D C harith hreal K (classOf D C K.subgroup y) =
          (i, C.positiveLevelHomeomorph D K.subgroup harith
            (LevelSpace.mk K.subgroup (p, Q))) := by
  have h1 : (1 : Aˣ) * x.form.unit * (σ).units 1 =
      x.form.unit * AlgebraInvolution.scalarUnits (1 : ℚˣ) := by
    simp
  let x' := transport D C x x.form 1 1 zero_lt_one h1
  refine ⟨similitudeEquiv (leftScalarEmbedding_injective D) (ref i).frame
      ⟨(transport D C x' (ref i).form g c hc he).frame,
        (transport D C x' (ref i).form g c hc he).frame_similitude⟩, ?_⟩
  intro y r hr hframe htwist
  have hright (d a a' : A) : D.harrisHodgePELForm C (a * d) a' =
      D.harrisHodgePELForm C a (a' * σ d) := D.harrisHodgePELForm_right C d a a'
  obtain ⟨r', hr'⟩ : ∃ r' : ℚˣ, (r' : ℚ) = r := ⟨Units.mk0 r hr.ne', rfl⟩
  have hr'pos : 0 < (r' : ℚ) := hr' ▸ hr
  have hy : (1 : Aˣ) * y.form.unit * (σ).units 1 =
      x.form.unit * AlgebraInvolution.scalarUnits r' := by
    apply Units.ext
    exact (regularFormTwist_similitude_iff σ (D.harrisHodgePELForm C) hright
      (D.harrisHodgePELForm_nondegenerate C) y.form.unit x.form.unit 1 r').mp (fun a a' => by
        rw [Units.val_one, mul_one, mul_one, hr']
        exact htwist a a')
  let y' := transport D C y x.form 1 r' hr'pos hy
  refine ⟨HarrisPeriodReference.hodgeDomainEquiv D C (ref i) hreal
    (transport D C y' (ref i).form g c hc he).hodge, ?_, ?_⟩
  · rw [HarrisPeriodReference.hodgeDomainEquiv_I]
    change (regularUnitDiagonal ℝ g : B) * ((regularUnitDiagonal ℝ (1 : Aˣ) : B) *
        y.hodge.hom Complex.I * (↑(regularUnitDiagonal ℝ (1 : Aˣ))⁻¹ : B)) *
        (↑(regularUnitDiagonal ℝ g)⁻¹ : B) = _
    simp only [map_one, inv_one, Units.val_one, one_mul, mul_one]
  · have hf : (transport D C y' (ref i).form g c hc he).frame =
        (transport D C x' (ref i).form g c hc he).frame := by
      change y.frame * (regularUnitDiagonal Af 1)⁻¹ * (regularUnitDiagonal Af g)⁻¹ =
        x.frame * (regularUnitDiagonal Af 1)⁻¹ * (regularUnitDiagonal Af g)⁻¹
      rw [hframe]
    have hQ : similitudeEquiv (leftScalarEmbedding_injective D) (ref i).frame
        ⟨(transport D C y' (ref i).form g c hc he).frame,
          (transport D C y' (ref i).form g c hc he).frame_similitude⟩ =
      similitudeEquiv (leftScalarEmbedding_injective D) (ref i).frame
        ⟨(transport D C x' (ref i).form g c hc he).frame,
          (transport D C x' (ref i).form g c hc he).frame_similitude⟩ :=
      congrArg _ (Subtype.ext hf)
    rw [← classOf_transport D C K.subgroup y x.form 1 r' hr'pos hy,
      periodLevelEquiv_classOf D C harith hreal K y' i g c hc he]
    change (i, C.positiveLevelHomeomorph D K.subgroup harith (LevelSpace.mk K.subgroup
      (HarrisPeriodReference.hodgeDomainEquiv D C (ref i) hreal
        (transport D C y' (ref i).form g c hc he).hodge,
       similitudeEquiv (leftScalarEmbedding_injective D) (ref i).frame
        ⟨(transport D C y' (ref i).form g c hc he).frame,
          (transport D C y' (ref i).form g c hc he).frame_similitude⟩))) = _
    rw [hQ]

end Langlands.Shimura.PEL.HarrisRegularPeriod
