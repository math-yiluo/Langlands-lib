import Langlands.Endoscopy.StableOrbit.Normalization
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Constructing orbital families from one centralizer measure -/

noncomputable section
namespace Langlands.Endoscopy.StableOrbit

open MeasureTheory MulAction TwistedConjugacy QuotientIntegration

universe u v w t

variable {Γ : Type u} {G : Type v} {X : Type w} [Group Γ] [Group G]
  [MulDistribMulAction Γ G] [MulAction Γ X] [MulAction G X]
  {x : fixedPoints Γ X}

/-- The rational stabilizer at the base point maps into the geometric one. -/
def toIsotropy (G : Type v) [Group G] [MulDistribMulAction Γ G] [MulAction G X]
    (x : fixedPoints Γ X) : stabilizer (fixedGroup Γ G) x.val →* isotropy G x where
  toFun a := ⟨a.val.val, a.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Choose a transporter for a rational class. -/
def classTransporter (G : Type v) [Group G] [MulDistribMulAction Γ G] [MulAction G X]
    (x : fixedPoints Γ X) (c : RationalClasses G x) : Transporter G x :=
  ⟨c.out.property.1.choose, (congrArg (fun y => y ∈ fixedPoints Γ X)
    c.out.property.1.choose_spec).mpr c.out.property.2⟩

theorem rationalClass_classTransporter (c : RationalClasses G x) :
    rationalClass G x (classTransporter G x c) = c := by
  refine Eq.trans ?_ (Quotient.out_eq c)
  exact congrArg (Quotient.mk _) (Subtype.ext c.out.property.1.choose_spec)

variable [SMulDistribClass Γ G X]
  (hc : ∀ a d : isotropy G x, Commute a d) (g : Transporter G x)

include hc in
private theorem conj_fixed (a : G) (ha : a ∈ isotropy G x) :
    g.val * a * g.val⁻¹ ∈ fixedGroup Γ G ↔ a ∈ fixedGroup Γ G := by
  have he (σ : Γ) : σ • (g.val * a * g.val⁻¹) = g.val * (σ • a) * g.val⁻¹ := by
    have h : g.val⁻¹ * (σ • g.val) * (σ • a) = (σ • a) * (g.val⁻¹ * (σ • g.val)) :=
      congrArg Subtype.val (hc ((transporterCocycle G x g).val σ) (σ • (⟨a, ha⟩ : isotropy G x))).eq
    rw [smul_mul', smul_mul', smul_inv']
    calc
      _ = g.val * (g.val⁻¹ * (σ • g.val) * (σ • a)) * (σ • g.val)⁻¹ := by group
      _ = _ := by rw [h]; group
  constructor
  · intro h σ
    have hσ := (he σ).symm.trans (h σ)
    exact mul_left_cancel (mul_right_cancel hσ)
  · intro h σ
    rw [he, h σ]

omit [MulDistribMulAction Γ G] [SMulDistribClass Γ G X] in
private theorem conj_mem (g a : G) :
    g⁻¹ * a * g ∈ isotropy G x ↔ a • (g • x.val) = g • x.val := by
  change (g⁻¹ * a * g) • x.val = x.val ↔ _
  rw [mul_smul, mul_smul, inv_smul_eq_iff]

variable [TopologicalSpace G] [IsTopologicalGroup G]

include hc in
/-- Conjugation by a geometric transporter gives a continuous isomorphism
between the two rational stabilizers for the induced point topologies. -/
def rationalStabilizerTransport : stabilizer (fixedGroup Γ G) x.val ≃ₜ*
    stabilizer (fixedGroup Γ G) (g.val • x.val) where
  toFun a := ⟨⟨g.val * a.val.val * g.val⁻¹, (conj_fixed hc g _ a.property).2 a.val.property⟩, by
    change (g.val * a.val.val * g.val⁻¹) • (g.val • x.val) = g.val • x.val
    rw [mul_smul, inv_smul_smul, mul_smul, show a.val.val • x.val = x.val from a.property]⟩
  invFun d := by
    have hd := (conj_mem (x := x) g.val d.val.val).2 d.property
    exact ⟨⟨g.val⁻¹ * d.val.val * g.val, (conj_fixed hc g _ hd).1 (by
      rw [show g.val * (g.val⁻¹ * d.val.val * g.val) * g.val⁻¹ = d.val.val by group]
      exact d.val.property)⟩, hd⟩
  left_inv a := by
    apply Subtype.ext; apply Subtype.ext
    change g.val⁻¹ * (g.val * a.val.val * g.val⁻¹) * g.val = a.val.val
    group
  right_inv d := by
    apply Subtype.ext; apply Subtype.ext
    change g.val * (g.val⁻¹ * d.val.val * g.val) * g.val⁻¹ = d.val.val
    group
  map_mul' a d := by
    apply Subtype.ext; apply Subtype.ext
    change g.val * (a.val.val * d.val.val) * g.val⁻¹ =
      g.val * a.val.val * g.val⁻¹ * (g.val * d.val.val * g.val⁻¹)
    group
  continuous_toFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
      continuous_const
  continuous_invFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
      continuous_const

omit [SMulDistribClass Γ G X] in
theorem isClosed_rationalStabilizer (h : IsClosed (isotropy G x : Set G)) :
    IsClosed (stabilizer (fixedGroup Γ G) (g.val • x.val) : Set (fixedGroup Γ G)) := by
  have he : (stabilizer (fixedGroup Γ G) (g.val • x.val) : Set (fixedGroup Γ G)) =
      (fun a : fixedGroup Γ G => g.val⁻¹ * a.val * g.val) ⁻¹' (isotropy G x : Set G) := by
    ext a
    exact (conj_mem (x := x) g.val a.val).symm
  rw [he]
  exact h.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)

variable (h : IsClosed (isotropy G x : Set G))
  [T2Space (fixedGroup Γ G)] [LocallyCompactSpace (fixedGroup Γ G)]
  [MeasurableSpace (fixedGroup Γ G)] [BorelSpace (fixedGroup Γ G)]
  {T : Type t} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
  [MeasurableSpace T] [BorelSpace T]
  (e : T ≃ₜ* stabilizer (fixedGroup Γ G) x.val)
  (dg : Measure (fixedGroup Γ G)) [dg.IsHaarMeasure] [dg.Regular] [dg.IsMulRightInvariant]
  (dt : Measure T) [dt.IsHaarMeasure] [dt.Regular] [dt.IsMulRightInvariant]

include h in
private theorem quotientExists :
    let H := stabilizer (fixedGroup Γ G) (g.val • x.val)
    let d := e.trans (rationalStabilizerTransport hc g)
    letI := isMulRightInvariant_map d dt
    letI : MeasurableSpace (LeftQuotient H) := borel _
    letI : BorelSpace (LeftQuotient H) := ⟨rfl⟩
    CompatibleMeasureExists H dg (dt.map d) := by
  let H := stabilizer (fixedGroup Γ G) (g.val • x.val)
  let d := e.trans (rationalStabilizerTransport hc g)
  let := isMulRightInvariant_map d dt
  let : MeasurableSpace (LeftQuotient H) := borel _
  let : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  have : (dt.map d).Regular := Measure.Regular.map d.toHomeomorph
  have := d.isHaarMeasure_map dt
  exact compatibleMeasureExists H (isClosed_rationalStabilizer g h) dg (dt.map d)

/-- A system of representatives and quotient measures using one centralizer measure. -/
def normalizedFamily : OrbitalFamily G x where
  repr := classTransporter G x
  class_repr := rationalClass_classTransporter
  measurableSpace _ := borel _
  measure c := (quotientExists hc (classTransporter G x c) h e dg dt).choose

theorem normalizedFamily_isNormalized :
    IsNormalized G x ((toIsotropy G x).comp e.toMonoidHom) dg dt
      (normalizedFamily hc h e dg dt) := by
  intro c
  let k := classTransporter G x c
  let : MeasurableSpace (LeftQuotient (stabilizer (fixedGroup Γ G) (k.val • x.val))) := borel _
  have hb : BorelSpace (LeftQuotient (stabilizer (fixedGroup Γ G) (k.val • x.val))) := ⟨rfl⟩
  exact ⟨isClosed_rationalStabilizer k h, hb, e.trans (rationalStabilizerTransport hc k),
    fun _ => rfl, (quotientExists hc k h e dg dt).choose_spec⟩

end Langlands.Endoscopy.StableOrbit
