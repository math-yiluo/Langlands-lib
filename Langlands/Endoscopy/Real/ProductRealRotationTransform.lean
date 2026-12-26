import Langlands.Endoscopy.Real.ProductRealRotationClasses
import Langlands.Endoscopy.Real.ProductRealRotationFourier

/-! # Inversion of the sums weighted by the Galois invariant of a real rotation -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.RotationDatum

open EllipticPlanes EllipticCohomology TorusCocycle
open EvenOrthogonal (full)

attribute [local instance] galoisAction

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z : PairSigns m} {e : Chart d z}
  {hn : s.NO = 2 * (m + 1)} {E : ComplexChart e} {a : Torus s}
  (ha : StrongRotation (coords a)) {δ : full m d}
  (x : (datum hn E a).Transporter)

/-- The weight on a rational class as a character of the dual signs modulo scalars. -/
def classWeight (c : (datum hn E a).RationalClasses) : RotationDual m →* ℂˣ :=
  rotationLabel (rationalSigns hn E ha c)

theorem classWeight_injective (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    (ha : StrongRotation (coords a)) :
    Function.Injective (classWeight (hn := hn) (E := E) ha) :=
  (rotationLabel_injective z).comp (rationalSigns hn E ha).injective

/-- The weight reads the Galois invariant of any representative transporter. -/
theorem classWeight_class (t : PairSigns m) :
    classWeight ha ((datum hn E a).rationalClass x) (toRotationDual m t) =
      Ordinary.pairing m ((cohomology hn E ha).symm ((datum hn E a).invariant x).val) t := by
  rw [← rationalSigns_class hn E ha x,kernelEquiv_apply,Equiv.symm_apply_apply,
    Ordinary.pairing_signEquiv,classWeight,rotationLabel_apply]

theorem classWeight_character (hx : ExtendsReal ((datum hn E a).endpoint x).val.val δ) :
    classWeight ha ((datum hn E a).rationalClass x) = (transporterCycle_spec ha x hx).character ha := by
  obtain ⟨r,hr⟩ := rotationMark_of_geometric hn E ha (endpoint_geometric x hx)
  rw [classWeight,rationalSigns_eq ha x hx hr,(transporterCycle_spec ha x hx).character_eq ha hr]

theorem classWeight_opposite {P : EllipticPairing.Pairing m} (hP : EllipticPairing.Normalized P)
    (c : (datum hn E a).RationalClasses) (t : PairSigns m) :
    classWeight ha c (toRotationDual m t) =
      EllipticPairing.opposite P t ((rationalSigns hn E ha c).val / z) 0 1 := by
  rw [Ordinary.opposite_eq hP,Ordinary.pairing_signEquiv,classWeight,rotationLabel_apply]

/-- Any lift of the ordinary invariant to twisted cohomology gives the same
weight at a dual sign with zero lattice component. -/
theorem classWeight_lift {P : EllipticPairing.Pairing m} (hP : EllipticPairing.Normalized P)
    {p : EllipticCohomology.H1 m}
    (hp : cohomology hn E ha (Ordinary.forget m p) = ((datum hn E a).invariant x).val)
    (t : PairSigns m) :
    classWeight ha ((datum hn E a).rationalClass x) (toRotationDual m t) =
      P (EllipticWeil.normalClass m (t,1)) p := by
  rw [classWeight_class,← hp,Equiv.symm_apply_apply,Ordinary.pairing_forget hP]

variable (f : (datum hn E a).RationalClasses → ℂ)

/-- Weighted sum over the rational conjugacy classes of one geometric orbit. -/
def classTransform (t : RotationDual m) : ℂ :=
  ∑ᶠ c, (classWeight ha c t : ℂ) * f c

theorem classTransform_one : classTransform ha f 1 = ∑ᶠ c, f c := by
  simp [classTransform]

theorem classTransform_eq : classTransform ha f =
    rotationTransform (f ∘ (rationalSigns hn E ha).symm) := by
  funext t
  rw [classTransform,← finsum_comp_equiv (rationalSigns hn E ha).symm,finsum_eq_sum_of_fintype]
  simp only [classWeight,Equiv.apply_symm_apply,rotationTransform,Function.comp_apply]

/-- Inversion at any rational class, using the full dual quotient in the average. -/
theorem classTransform_inversion (c : (datum hn E a).RationalClasses) :
    (∑ t, (classWeight ha c t : ℂ) * classTransform ha f t) / (2 : ℂ) ^ m = f c := by
  rw [classTransform_eq,classWeight,rotationTransform_inversion,Function.comp_apply,
    Equiv.symm_apply_apply]

theorem classTransform_injective (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    (ha : StrongRotation (coords a)) :
    Function.Injective (classTransform (hn := hn) (E := E) ha) := by
  intro f g h
  funext c
  rw [← classTransform_inversion ha f c,← classTransform_inversion ha g c,h]

/-- Detect constancy across the rational classes by weighted sums. -/
theorem classTransform_constant_iff (b : ℂ) :
    (∀ t, classTransform ha f t = (∑ r : RotationSigns z, (rotationLabel r t : ℂ)) * b) ↔
      ∀ c, f c = b := by
  rw [classTransform_eq,rotationTransform_constant_iff]
  exact ((rationalSigns hn E ha).symm.surjective.forall (p := fun c => f c = b)).symm

/-- Inversion at an actual geometric real point, expressed by any transporter
whose endpoint is its complex extension. -/
theorem real_inversion (hx : ExtendsReal ((datum hn E a).endpoint x).val.val δ)
    (g : Quotient (realSOSetoid {δ | GeometricSOConjugate (e.rotate (a ∘ chamberOrder hn)) δ}) → ℂ) :
    (∑ t, ((transporterCycle_spec ha x hx).character ha t : ℂ) *
      classTransform ha (g ∘ realClassesEquiv hn E ha) t) / (2 : ℂ) ^ m =
        g (Quotient.mk _ ⟨δ,endpoint_geometric x hx⟩) := by
  rw [← classWeight_character ha x hx,classTransform_inversion,Function.comp_apply,
    realClassesEquiv_class ha x hx]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.RotationDatum
