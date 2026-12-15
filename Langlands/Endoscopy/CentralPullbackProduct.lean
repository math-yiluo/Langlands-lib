import Langlands.Endoscopy.CentralPullbackStatement

/-! # A product with central inversion and a nontrivial central character -/

noncomputable section

namespace Langlands.Endoscopy.RationalPullback.Central.Product

open MeasureTheory Langlands.QuotientIntegration

universe u

variable {H : Type u} [Group H] (Λ : Subgroup H)

/-- The rational subgroup is trivial in the circle direction. -/
abbrev rational := (⊥ : Subgroup Circle).prod Λ

/-- The full first factor. -/
abbrev axis (H : Type u) [Group H] := (MonoidHom.snd Circle H).ker

def centralPoint (z : Circle) : axis H := ⟨(z, 1), rfl⟩

/-- Projection to the second quotient. -/
def base : LeftQuotient (rational Λ) → LeftQuotient Λ :=
  Quotient.map' Prod.snd (by
    intro x y h
    rw [QuotientGroup.rightRel_apply] at h ⊢
    exact h.2)

/-- The first coordinate on the rational quotient. -/
def first : LeftQuotient (rational Λ) → Circle :=
  descend (rational Λ) Prod.fst (by
    intro h g
    change h.val.1 * g.1 = g.1
    rw [show h.val.1 = 1 from h.property.1, one_mul])

/-- The slice at first coordinate one. -/
def slice : LeftQuotient Λ → LeftQuotient (rational Λ) :=
  Quotient.map' (fun h => ((1 : Circle), h)) (by
    intro x y h
    rw [QuotientGroup.rightRel_apply] at h ⊢
    exact ⟨show (1 : Circle) * 1⁻¹ = 1 by simp, h⟩)

variable [TopologicalSpace H] [IsTopologicalGroup H]

/-- Invert the central factor and fix the second factor. -/
def inversion (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] :
    Circle × H ≃ₜ* Circle × H where
  toFun g := (g.1⁻¹, g.2)
  invFun g := (g.1⁻¹, g.2)
  left_inv g := by simp
  right_inv g := by simp
  map_mul' g h := by simp [mul_comm (h.1⁻¹)]
  continuous_toFun := continuous_fst.inv.prodMk continuous_snd
  continuous_invFun := continuous_fst.inv.prodMk continuous_snd

/-- The weight is `z⁻²` and the central character is `z`. -/
def datum : Datum (rational Λ) (axis H) where
  central := by
    intro z hz
    apply Subgroup.mem_center_iff.mpr
    intro g
    exact Prod.ext (mul_comm g.1 z.1) (show g.2 * z.2 = z.2 * g.2 by
      rw [show z.2 = 1 from hz, one_mul, mul_one])
  θ := inversion H
  rational g := by
    change (g.1⁻¹ = 1 ∧ g.2 ∈ Λ) ↔ (g.1 = 1 ∧ g.2 ∈ Λ)
    simp
  stable _ := Iff.rfl
  ω := ((MonoidHom.fst Circle H)⁻¹) ^ 2
  trivial g hg := by
    change (g.1⁻¹)^2 = 1
    rw [show g.1 = 1 from hg.1, inv_one, one_pow]
  χ := (MonoidHom.fst Circle H).comp (axis H).subtype
  intersection _ hz := hz.1
  compatible z := by
    change z.val.1⁻¹ = z.val.1 * (z.val.1⁻¹)^2
    simp [pow_two, ← mul_assoc]

def chart : Section (axis H) (base Λ) where
  repr := slice Λ
  coord y := centralPoint (first Λ y)
  proj_repr q := by induction q using Quotient.inductionOn with | h g => rfl
  invariant z y := by
    induction y using Quotient.inductionOn with
    | h g =>
      change leftQuotientMap Λ (g.2 * z.val.2) = leftQuotientMap Λ g.2
      rw [show z.val.2 = 1 from z.property, mul_one]
  factor y := by
    induction y using Quotient.inductionOn with
    | h g =>
      change leftQuotientMap (rational Λ) ((1 : Circle) * g.1, g.2 * 1) =
        leftQuotientMap (rational Λ) g
      rw [one_mul, mul_one]

variable [MeasurableSpace (LeftQuotient Λ)] [BorelSpace (LeftQuotient Λ)]
  [MeasurableSpace (LeftQuotient (rational Λ))] [BorelSpace (LeftQuotient (rational Λ))]

/-- Measure and the precise inputs to the unitary action in these coordinates. -/
structure Model where
  ν : Measure (LeftQuotient Λ)
  weight : Continuous (datum Λ).ω
  projection : Measurable (base Λ)
  measurable : MeasurableSection (datum Λ) (chart Λ)
  invariant : Invariant (datum Λ) (chart Λ) ν

/-- In the product, right invariance on the second quotient supplies the model. -/
def model (ν : Measure (LeftQuotient Λ))
    (hν : ∀ h, MeasurePreserving (rightTranslate Λ h) ν ν) : Model Λ where
  ν := ν
  weight := by
    change Continuous (fun g : Circle × H => (g.1⁻¹)^2)
    exact continuous_fst.inv.pow 2
  projection := by
    apply Continuous.measurable
    apply (leftQuotient_isOpenQuotientMap (rational Λ)).isQuotientMap.continuous_iff.mpr
    exact (leftQuotient_isOpenQuotientMap Λ).continuous.comp continuous_snd
  measurable := by
    constructor
    · apply Continuous.measurable
      apply (leftQuotient_isOpenQuotientMap Λ).isQuotientMap.continuous_iff.mpr
      exact (leftQuotient_isOpenQuotientMap (rational Λ)).continuous.comp
        (continuous_const.prodMk continuous_id)
    · apply Continuous.measurable
      apply (leftQuotient_isOpenQuotientMap (rational Λ)).isQuotientMap.continuous_iff.mpr
      exact continuous_subtype_val.comp continuous_fst
  invariant := by
    unfold Invariant
    refine ⟨fun x => ?_, ?_, ?_⟩
    · convert hν x.2 using 1
      funext q
      induction q using Quotient.inductionOn with | h g => rfl
    · convert MeasurePreserving.id ν using 1
      funext q
      induction q using Quotient.inductionOn with | h g => rfl
    · convert (measurable_id : Measurable (id : LeftQuotient Λ → LeftQuotient Λ)) using 1
      funext q
      induction q using Quotient.inductionOn with | h g => rfl

/-- A concrete check of the sign of the central multiplier. -/
def ProductStatement : Prop :=
  ∀ {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (Λ : Subgroup H)
    [MeasurableSpace (LeftQuotient Λ)] [BorelSpace (LeftQuotient Λ)]
    [MeasurableSpace (LeftQuotient (rational Λ))] [BorelSpace (LeftQuotient (rational Λ))]
    (ν : Measure (LeftQuotient Λ)) (hν : ∀ h, MeasurePreserving (rightTranslate Λ h) ν ν),
    let D := datum Λ
    let S := chart Λ
    let μ := (model Λ ν hν).ν
    D.χ ≠ 1 ∧
    (∀ (z : Circle) (h : H) q, multiplier D S (z, h) q = z ∧
      base Λ (twisted D S (z, h) q) = rightTranslate Λ h q) ∧
    ∃ R T, Realizes D S μ R T ∧
      ∀ (d : rational Λ) (z : Circle) (h : H) (v : Lp ℂ 2 μ),
        T d (z, h) v = R (z, h) v ∧
        (T d (z, h) v : LeftQuotient Λ → ℂ) =ᵐ[μ] fun q => (z : ℂ) * v (rightTranslate Λ h q)

end Langlands.Endoscopy.RationalPullback.Central.Product
