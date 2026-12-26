import Langlands.Endoscopy.Real.ProductRealRotationKernel
import Langlands.Endoscopy.Real.ProductRealRotationPairing

/-! # Real endpoints of Galois transporters for elliptic rotations -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.RotationDatum

open EllipticPlanes EllipticCohomology TorusCocycle
open EvenOrthogonal (full)

local notation "Γ" => (ℂ ≃ₐ[ℝ] ℂ)
attribute [local instance] galoisAction

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z r : PairSigns m} {e : Chart d z}
  {hn : s.NO = 2 * (m + 1)} {E : ComplexChart e} {a : Torus s}
  (ha : StrongRotation (coords a)) {δ : full m d}
  (x : (datum hn E a).Transporter)

/-- The inverse transporter intertwines the reference rotation with the endpoint. -/
theorem endpoint_intertwines :
    x.val.val⁻¹ * chartRotation hn E (coords a) =
      ((datum hn E a).endpoint x).val.val * x.val.val⁻¹ := by
  change _ = x.val.val⁻¹ * chartRotation hn E (coords a) * x.val.val * x.val.val⁻¹
  rw [mul_assoc, mul_inv_cancel, mul_one]

theorem endpoint_geometric (hx : ExtendsReal ((datum hn E a).endpoint x).val.val δ) :
    GeometricSOConjugate (e.rotate (a ∘ chamberOrder hn)) δ :=
  ⟨_,_,E.rotate_real _,hx,x.val⁻¹,endpoint_intertwines x⟩

/-- The ordinary cycle obtained by reading the transporter cocycle in the centralizer chart. -/
def transporterCycle : Ordinary.cycles m :=
  (Ordinary.cocycleEquiv (chart hn E ha) (chart_conjugation hn E ha)).symm
    ((datum hn E a).transporterCocycle x)

theorem transporterCycle_spec (hx : ExtendsReal ((datum hn E a).endpoint x).val.val δ) :
    IsRotationInvariant hn E a δ (transporterCycle ha x).val := by
  refine ⟨_,x.val⁻¹,hx,endpoint_intertwines x, (boundary_iff x.val _).mp ?_⟩
  rw [← chart_apply hn E ha,← Ordinary.cocycleEquiv_conj _ (chart_conjugation hn E ha)
    (transporterCycle ha x),transporterCycle,Equiv.apply_symm_apply]
  rfl

theorem invariant_eq (hx : ExtendsReal ((datum hn E a).endpoint x).val.val δ)
    (hr : RotationMark hn E a δ r) :
    (datum hn E a).invariant x = kernelEquiv hn E ha ⟨r,hr.signature⟩ := by
  apply Subtype.ext
  rw [kernelEquiv_apply]
  have hc : Ordinary.classOf m (transporterCycle ha x) = Ordinary.signEquiv m (r / z) :=
    (transporterCycle_spec ha x hx).class_eq ha hr
  change _ = cohomology hn E ha (Ordinary.signEquiv m (r / z))
  rw [← hc,cohomology,Ordinary.galoisEquiv_classOf,transporterCycle,Equiv.apply_symm_apply]
  rfl

theorem rationalSigns_eq (hx : ExtendsReal ((datum hn E a).endpoint x).val.val δ)
    (hr : RotationMark hn E a δ r) :
    rationalSigns hn E ha ((datum hn E a).rationalClass x) = ⟨r,hr.signature⟩ := by
  apply (kernelEquiv hn E ha).injective
  rw [rationalSigns_class,invariant_eq ha x hx hr]

theorem rationalSigns_eq_iff (hx : ExtendsReal ((datum hn E a).endpoint x).val.val δ) :
    (rationalSigns hn E ha ((datum hn E a).rationalClass x)).val = r ↔
      RotationMark hn E a δ r := by
  obtain ⟨q,hq⟩ := rotationMark_of_geometric hn E ha (endpoint_geometric x hx)
  constructor
  · rw [rationalSigns_eq ha x hx hq]
    exact fun h => (show q = r from h) ▸ hq
  · exact fun hr => congrArg Subtype.val (rationalSigns_eq ha x hx hr)

/-- All geometric real points occur as endpoints, even before imposing strong regularity. -/
theorem exists_transporter (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    (hδ : GeometricSOConjugate (e.rotate (a ∘ chamberOrder hn)) δ) :
    ∃ y : (datum hn E a).Transporter, ExtendsReal ((datum hn E a).endpoint y).val.val δ := by
  obtain ⟨b,hb⟩ := E.exists_extension δ
  have he : ExtendsReal (chartRotation hn E (coords a)) (e.rotate (a ∘ chamberOrder hn)) :=
    E.rotate_real _
  obtain ⟨g,hg⟩ := (geometricSOConjugate_iff he hb).mp hδ
  have h : ExtendsReal ((datum hn E a).space.conj g⁻¹ (datum hn E a).base).val δ := by
    change ExtendsReal ((g.val⁻¹)⁻¹ * chartRotation hn E (coords a) * g.val⁻¹) δ
    rwa [inv_inv,hg,mul_assoc,mul_inv_cancel,mul_one]
  exact ⟨⟨g⁻¹,(fixed_iff _).mpr ⟨δ,h⟩⟩,h⟩

private theorem signs_of_cast (hr : RotationMark hn E a δ r)
    (S : Set (full m d)) (hS : S = RotationOrbit hn E a) (hδ : δ ∈ S) :
    (Eq.mpr (congrArg (fun U => Quotient (realSOSetoid U) ≃ RotationSigns z) hS)
      (rotationClassEquiv hn E ha.1)) (Quotient.mk _ ⟨δ,hδ⟩) = ⟨r,hr.signature⟩ := by
  subst S
  apply Subtype.ext
  exact ((rotationSigns_spec ha.1 ⟨δ,hδ⟩).conjugate_iff ha.1 hr).mp
    ⟨1,(one_mul _).trans (mul_one _).symm⟩

theorem geometricSigns_eq (hr : RotationMark hn E a δ r)
    (hδ : GeometricSOConjugate (e.rotate (a ∘ chamberOrder hn)) δ) :
    geometricRotationClassEquiv hn e ha (Quotient.mk _ ⟨δ,hδ⟩) = ⟨r,hr.signature⟩ := by
  have he : E = Classical.choice (realEllipticComplexification m d z e) := Subsingleton.elim _ _
  subst E
  exact signs_of_cast ha hr _ (rotationOrbit_eq_geometric hn _ ha).symm hδ

/-- Comparison of rational classes in the Galois datum with real special
orthogonal conjugacy classes in the geometric orbit. -/
def realClassesEquiv (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    (ha : StrongRotation (coords a)) :
    (datum hn E a).RationalClasses ≃
      Quotient (realSOSetoid {δ | GeometricSOConjugate (e.rotate (a ∘ chamberOrder hn)) δ}) :=
  (rationalSigns hn E ha).trans (geometricRotationClassEquiv hn e ha).symm

theorem realClassesEquiv_class (hx : ExtendsReal ((datum hn E a).endpoint x).val.val δ) :
    realClassesEquiv hn E ha ((datum hn E a).rationalClass x) =
      Quotient.mk _ ⟨δ,endpoint_geometric x hx⟩ := by
  obtain ⟨r,hr⟩ := rotationMark_of_geometric hn E ha (endpoint_geometric x hx)
  rw [realClassesEquiv,Equiv.trans_apply,Equiv.symm_apply_eq,rationalSigns_eq ha x hx hr,
    geometricSigns_eq ha hr]

include ha in
theorem rationalClass_eq_iff {γ : full m d} (y : (datum hn E a).Transporter)
    (hx : ExtendsReal ((datum hn E a).endpoint x).val.val δ)
    (hy : ExtendsReal ((datum hn E a).endpoint y).val.val γ) :
    (datum hn E a).rationalClass x = (datum hn E a).rationalClass y ↔ SOConjugate δ γ := by
  rw [← (realClassesEquiv hn E ha).injective.eq_iff,realClassesEquiv_class ha x hx,
    realClassesEquiv_class ha y hy,Quotient.eq]
  rfl

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.RotationDatum
