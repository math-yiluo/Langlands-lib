import Langlands.Shimura.PEL.HarrisKottwitzChangeRelative
import Langlands.Shimura.PEL.HarrisRegularFormHasseKernel
import Langlands.Shimura.PEL.HarrisCentralPeriods
import Langlands.Shimura.PEL.HarrisFormArithmetic

/-! # Separating the ambient form from a locally trivial change -/

noncomputable section

open NumberField Langlands.CentralSimple Langlands.Global Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzGlobal
open Langlands.Shimura.CentralSimpleUnitaryData
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open private regularRationalUnits_commute regularExtendedUnits_commute extendUnit_scalar_mul
  from Langlands.Shimura.PEL.HarrisKottwitzRegularStableFibre
open private HasGramFactor exists_locallyStandardRegularForm_of_factors classOf_eq_of_transform
  from Langlands.Shimura.PEL.HarrisRegularFormHasseKernel
open private multiplier inverse_equation from Langlands.Shimura.PEL.RegularFormFrames

section BaseChange

variable {A : Type} [Ring A] [Algebra ℚ A] {τ : AlgebraInvolution ℚ A} {g : τ.similitudes}
  {R T : Type} [CommRing R] [Algebra ℚ R] [CommRing T] [Algebra ℚ T] {x y m : Aˣ}

theorem GramRelatedAt.map (f : R →ₐ[ℚ] T) (h : GramRelatedAt τ g R x y) :
    GramRelatedAt τ g T x y := by
  obtain ⟨c, z, hz, he⟩ := h
  let j := Units.map (changeCoefficients (A := A) f).toMonoidHom
  have hj (a : Aˣ) : j (extendUnit (F := ℚ) R a) = extendUnit (F := ℚ) T a := by
    apply Units.ext
    change changeCoefficients f ((1 : R) ⊗ₜ[ℚ] a.val) = _
    rw [changeCoefficients_tmul, _root_.map_one]
    rfl
  have hs : j (scalarUnits c) = scalarUnits (Units.map f.toMonoidHom c) :=
    Units.ext (changeCoefficients_scalar f c.val)
  have hu : j ((τ.baseChange R).units z) = (τ.baseChange T).units (j z) :=
    Units.ext (changeCoefficients_involution τ f z.val)
  refine ⟨Units.map f.toMonoidHom c, j z, ?_, ?_⟩
  · change Commute (j z) (extendUnit (F := ℚ) T (τ.underlyingUnit g))
    rw [← hj]
    exact hz.map j
  · rw [← hj, he, leftGram, _root_.map_mul, _root_.map_mul, _root_.map_mul, hs, hu, hj]
    rfl

theorem GramRelatedAt.mul_left_iff (m : Aˣ) :
    GramRelatedAt τ g R (m * x) (m * y) ↔ GramRelatedAt τ g R x y := by
  have he (a : Aˣ) : extendUnit (F := ℚ) R (m * a) =
      extendUnit (F := ℚ) R m * extendUnit (F := ℚ) R a :=
    _root_.map_mul (Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] R ⊗[ℚ] A).toMonoidHom) m a
  unfold GramRelatedAt
  rw [he, he, GramRelated.mul_left_iff]

theorem GramRelatedAt.of_rational (R : Type) [CommRing R] [Algebra ℚ R]
    (h : GramRelated τ g x y) : GramRelatedAt τ g R x y := by
  obtain ⟨c, z, hz, rfl⟩ := h
  let j := Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] R ⊗[ℚ] A).toMonoidHom
  refine ⟨Units.map (algebraMap ℚ R).toMonoidHom c, j z, hz.map j, ?_⟩
  rw [extendUnit_scalar_mul]
  change _ * j (x * τ.leftGram z) = _ * (j x * (τ.baseChange R).leftGram (extendUnit (F := ℚ) R z))
  rw [_root_.map_mul, leftGram_extendUnit]
  rfl

private theorem gramFactor (h : GramRelatedAt τ g R 1 y) : HasGramFactor τ y R := by
  obtain ⟨c, z, _, he⟩ := h
  have hi : extendUnit (F := ℚ) (A := A) R 1 = 1 :=
    _root_.map_one (Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] R ⊗[ℚ] A).toMonoidHom)
  rw [hi, one_mul, (scalarUnits_commute _ _).eq] at he
  exact ⟨z, c, congrArg Units.val he⟩

end BaseChange

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n} {γ : D.rationalInvolution.similitudes}

local notation "σ" => D.rationalInvolution
local notation "Gr" => (σ).leftGram
local notation "Af" => FiniteAdeles ℚ

variable (hD : D.IsDivision) (hreg : IsRegularRational D γ)

include hD hreg in
theorem LocallyGram.mul_iff {m x : Aˣ} (hm : LocallyGram (σ) γ m) :
    LocallyGram (σ) γ (m * x) ↔ LocallyGram (σ) γ x := by
  have ht (v : Place ℚ) : GramRelatedAt (σ) γ (placeCompletion ℚ v) m (m * x) ↔
      GramRelatedAt (σ) γ (placeCompletion ℚ v) 1 x := by
    simpa only [mul_one] using (GramRelatedAt.mul_left_iff (τ := σ) (g := γ)
      (R := placeCompletion ℚ v) (x := 1) (y := x) m)
  constructor
  · intro h v
    apply (ht v).mp
    have hc := regularExtendedUnits_commute D hD hreg (placeCompletion ℚ v)
    exact GramRelated.trans hc (GramRelated.symm hc (hm v)) (h v)
  · intro h v
    exact GramRelated.trans (regularExtendedUnits_commute D hD hreg (placeCompletion ℚ v))
      (hm v) ((ht v).mpr (h v))

include hD hreg in
theorem LocallyGram.of_related {x y : Aˣ} (hx : LocallyGram (σ) γ x) (h : GramRelated (σ) γ x y) :
    LocallyGram (σ) γ y := fun v =>
  GramRelated.trans (regularExtendedUnits_commute D hD hreg (placeCompletion ℚ v)) (hx v)
    (GramRelatedAt.of_rational _ h)

private theorem central_locallyGram (s : HarrisPeriodReference D) : LocallyGram (σ) γ s.form.unit := by
  have hi (R : Type) [CommRing R] [Algebra ℚ R] : extendUnit (F := ℚ) (A := A) R 1 = 1 :=
    _root_.map_one (Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] R ⊗[ℚ] A).toMonoidHom)
  intro v
  rcases v with v | v
  · have hv : v = Rat.infinitePlace := Subsingleton.elim _ _
    subst v
    change GramRelatedAt (σ) γ Rat.infinitePlace.Completion 1 s.form.unit
    apply GramRelatedAt.map AdelicWeilRestriction.realRatCompletion.toAlgHom
    refine ⟨1, s.realRoot, Units.ext (s.realRoot_central _).eq, ?_⟩
    rw [hi, _root_.map_one, one_mul, one_mul]
    exact s.realRoot_norm.symm
  · let ev : Af →+* placeCompletion ℚ (.inr v) :=
      @AlgHom.toRingHom _ _ _ _ _ _ _ _ (AlgebraInvolution.finiteEvaluation v)
    let f : Af →ₐ[ℚ] placeCompletion ℚ (.inr v) :=
      { toRingHom := ev
        commutes' := fun r => DFunLike.congr_fun (Subsingleton.elim (ev.comp (algebraMap ℚ Af))
          (algebraMap ℚ (placeCompletion ℚ (.inr v)))) r }
    apply GramRelatedAt.map f
    refine ⟨multiplier s.frame, s.frame.val⁻¹, (s.frame_central _).inv_left, ?_⟩
    rw [hi, one_mul, leftGram, inverse_equation s.frame, (scalarUnits_commute _ _).eq,
      inv_mul_cancel_right]
    rfl

variable [IsScalarTower E K A]

include hD in
private theorem standard_of_locallyGram (b : VirtualChange (D := D) γ)
    (h : LocallyGram (σ) γ b.unit) :
    ∃ (s : LocallyStandardRegularForm (σ)) (r : ℚˣ), s.unit = scalarUnits r * b.unit := by
  have hr : GramRelatedAt (σ) γ Rat.infinitePlace.Completion 1 b.unit := h (.inl Rat.infinitePlace)
  have hf : HasGramFactor (σ) b.unit Af := by
    apply D.exists_harrisFiniteAdelicGram hD b.unit b.property
    intro v
    let f : placeCompletion ℚ (.inr v) →ₐ[ℚ] FiniteCompletion ℚ v :=
      { toRingHom := RingHom.id _
        commutes' := fun r => DFunLike.congr_fun (Subsingleton.elim
          (algebraMap ℚ (placeCompletion ℚ (.inr v))) (algebraMap ℚ (FiniteCompletion ℚ v))) r }
    exact gramFactor (GramRelatedAt.map f (h (.inr v)))
  exact exists_locallyStandardRegularForm_of_factors D b.unit b.property
    (gramFactor (hr.map AdelicWeilRestriction.realRatCompletion.symm.toAlgHom)) hf

variable [IsScalarTower ℚ K A] [IsScalarTower ℚ E K] [Module.Finite ℚ A]

namespace LocalGramLift

private def centre (q : HarrisRegularFormClasses D) : HarrisPeriodReference D :=
  HarrisPeriodReference.chosen D (harrisFormArithmetic D) q

private theorem centre_class (q : HarrisRegularFormClasses D) :
    LocallyStandardRegularForm.classOf (σ) (centre (D := D) q).form = q :=
  HarrisPeriodReference.classOf_chosen D _ q

/-- Multiply a Gram matrix by the central representative of a form class. -/
def change (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    (q : HarrisRegularFormClasses D) (x : LocalGramLift D γ) : VirtualChange (D := D) γ := by
  let s := centre (D := D) q
  refine VirtualChange.ofUnit hD hreg (s.form.unit * Gr x.unit)
    ((s.rationalCentral _).mul_left x.centralizes) ?_
  have he : (σ).units s.form.unit = s.form.unit := Units.ext s.form.symmetric
  rw [units_mul, he, leftGram, units_mul, units_units, (s.rationalCentral _).eq]

include hD hreg in
theorem change_locallyGram (q : HarrisRegularFormClasses D) (x : LocalGramLift D γ) :
    LocallyGram (σ) γ (change hD hreg q x).unit :=
  (LocallyGram.mul_iff hD hreg (central_locallyGram (centre (D := D) q))).mpr x.localGram

include hD hreg in
theorem exists_change (b : VirtualChange (D := D) γ) (hb : LocallyGram (σ) γ b.unit) :
    ∃ (q : HarrisRegularFormClasses D) (x : LocalGramLift D γ),
      b.Equivalent ℚ (change hD hreg q x) := by
  obtain ⟨t, r, hr⟩ := standard_of_locallyGram hD b hb
  let q := LocallyStandardRegularForm.classOf (σ) t
  let s := centre (D := D) q
  obtain ⟨g, c, _, hg⟩ := (LocallyStandardRegularForm.classOf_eq_iff (σ) s.form t).mp
    (centre_class (D := D) q)
  have he : g * s.form.unit * (σ).units g = t.unit * scalarUnits c := Units.ext hg
  have h : s.form.unit * Gr g = scalarUnits (c * r) * b.unit := by
    rw [leftGram, ← mul_assoc, (s.rationalCentral g).eq, he,
      ← (scalarUnits_commute c t.unit).eq, hr, _root_.map_mul, mul_assoc]
  have hc : Commute (Gr g) ((σ).underlyingUnit γ) := by
    have hh : Commute (s.form.unit * Gr g) ((σ).underlyingUnit γ) := by
      rw [h]
      exact (scalarUnits_commute _ _).mul_left b.unit_commute
    apply mul_left_cancel (a := s.form.unit)
    rw [← mul_assoc, hh.eq, ← mul_assoc s.form.unit, (s.rationalCentral ((σ).underlyingUnit γ)).eq, mul_assoc]
  have heq : GramRelated (σ) γ b.unit (s.form.unit * Gr g) :=
    ⟨c * r, 1, Commute.one_left _, by simpa only [leftGram, units_one, one_mul, mul_one] using h⟩
  have hl : LocallyGram (σ) γ (Gr g) := (LocallyGram.mul_iff hD hreg
    (central_locallyGram s)).mp (LocallyGram.of_related hD hreg hb heq)
  exact ⟨q, ⟨g, hc, hl⟩, (VirtualChange.equivalent_rat_iff_gramRelated _ _).mpr heq⟩

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [IsScalarTower ℚ E K] [Module.Finite ℚ A] in
private theorem transform_central (s : HarrisPeriodReference D) (g : Aˣ) :
    (σ).gramTransform (g, 1) s.form.unit = s.form.unit * Gr g := by
  rw [gramTransform_eq]
  change g * s.form.unit * (σ).units g * (scalarUnits (1 : ℚˣ))⁻¹ = _
  rw [_root_.map_one, inv_one, mul_one, ← (s.rationalCentral _).eq, mul_assoc, leftGram]

variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

include hD hreg C in
private theorem centre_eq_of_related (q q' : HarrisRegularFormClasses D) (x y : LocalGramLift D γ)
    (h : GramRelated (σ) γ (change hD hreg q x).unit (change hD hreg q' y).unit) : q = q' := by
  let s := centre (D := D) q
  let t := centre (D := D) q'
  let m := s.form.unit * Gr x.unit
  change GramRelated (σ) γ m (t.form.unit * Gr y.unit) at h
  obtain ⟨c, z, hz, he⟩ := h
  have hm : Commute m ((σ).underlyingUnit γ) := (s.rationalCentral _).mul_left x.centralizes
  have ht : (σ).gramTransform (z, c⁻¹) m = t.form.unit * Gr y.unit := by
    rw [he, gramTransform_eq]
    change z * m * (σ).units z * (scalarUnits c⁻¹)⁻¹ = _
    rw [_root_.map_inv, inv_inv, (regularRationalUnits_commute D hD hreg _ _ hz hm).eq,
      mul_assoc m, ← (scalarUnits_commute c _).eq, leftGram]
  have hclass : LocallyStandardRegularForm.classOf (σ) s.form =
      LocallyStandardRegularForm.classOf (σ) t.form := by
    apply classOf_eq_of_transform D C
    refine ⟨(y.unit, (1 : ℚˣ))⁻¹ * ((z, c⁻¹) * (x.unit, 1)), ?_⟩
    rw [mul_gramTransform, mul_gramTransform, transform_central]
    change (σ).gramTransform _ ((σ).gramTransform _ m) = _
    rw [ht, ← transform_central, ← mul_gramTransform, inv_mul_cancel, one_gramTransform]
  exact (centre_class (D := D) q).symm.trans (hclass.trans (centre_class (D := D) q'))

include hD hreg C in
theorem change_equivalent_iff (q q' : HarrisRegularFormClasses D) (x y : LocalGramLift D γ) :
    (change hD hreg q x).Equivalent ℚ (change hD hreg q' y) ↔
      q = q' ∧ relative hD hreg x = relative hD hreg y := by
  rw [VirtualChange.equivalent_rat_iff_gramRelated, relative_eq_iff]
  constructor
  · intro h
    have he := centre_eq_of_related hD hreg C q q' x y h
    subst q'
    exact ⟨rfl, (GramRelated.mul_left_iff (centre (D := D) q).form.unit).mp h⟩
  · rintro ⟨rfl, h⟩
    exact h.mul_left (centre (D := D) q).form.unit

end LocalGramLift
end Langlands.Shimura.PEL.KottwitzPointCount
