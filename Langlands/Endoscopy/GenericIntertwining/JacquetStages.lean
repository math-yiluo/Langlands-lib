import Langlands.Endoscopy.GenericIntertwining.WeylStepIntegral
import Langlands.Endoscopy.GenericIntertwining.RadicalProduct
import Langlands.Endoscopy.GenericIntertwining.Jacquet

/-! # Splitting a Jacquet integral in a common larger Levi -/

noncomputable section

open MeasureTheory

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {Q L U : Subgroup G} {D : OuterParabolic Q L U}
  [MeasurableSpace G] {V : Subgroup G} {Vi : Subgroup L}

/-- Coordinates on a Jacquet domain. The first factor is transported by
the outer long element and the second is included directly. -/
structure JacquetCoordinates (c o : JacquetCell V) (i : JacquetCell Vi) where
  product : RadicalProduct i.domain o.domain c.domain
  left : ∀ n : i.domain, (product.left n : G) = o.long * (n.val : G) * o.long⁻¹
  right : ∀ y : o.domain, (product.right y : G) = (y : G)

variable {c o : JacquetCell V} {i : JacquetCell Vi}
  {χ : V →* ℂˣ} {ψ : Vi →* ℂˣ}

namespace JacquetCoordinates

omit [LocallyCompactSpace G]

local instance subSecondCountable [SecondCountableTopology G] (H : Subgroup G) :
    SecondCountableTopology H :=
  TopologicalSpace.Subtype.secondCountableTopology (H : Set G)

variable (p : JacquetCoordinates c o i)

/-- The character on the inner radical is the pullback of the full character
by the transported inclusion. -/
def Matches (χ : V →* ℂˣ) (ψ : Vi →* ℂˣ) : Prop :=
  ∀ n : i.domain, χ (Subgroup.inclusion c.le (p.product.left n)) =
    ψ (Subgroup.inclusion i.le n)

omit [NonarchimedeanGroup G] in
theorem character (h : p.Matches χ ψ) (n : i.domain) (y : o.domain) :
    χ (Subgroup.inclusion c.le (p.product.chart (n, y))) =
      ψ (Subgroup.inclusion i.le n) * χ (Subgroup.inclusion o.le y) := by
  have he : Subgroup.inclusion c.le (p.product.right y) = Subgroup.inclusion o.le y :=
    Subtype.ext (p.right y)
  rw [p.product.mul, map_mul, map_mul, h n, he]

omit [NonarchimedeanGroup G] in
theorem argument {z : G} (hw : c.long = o.long * (i.long : G) * z)
    (n : i.domain) (y : o.domain) :
    c.long⁻¹ * (p.product.chart (n, y) : G) =
      z⁻¹ * (((i.long⁻¹ * n.val : L) : G) * (o.long⁻¹ * y)) := by
  rw [hw, p.product.mul, Subgroup.coe_mul, p.left, p.right, Subgroup.coe_mul,
    Subgroup.coe_inv, mul_inv_rev, mul_inv_rev]
  simp [mul_assoc]

/-- One common calibration set for the full measure and the product. -/
def Calibrated : Prop :=
  ∃ C : Set c.domain, MeasurableSet C ∧ c.μ C ≠ 0 ∧ c.μ C ≠ ⊤ ∧
    (i.μ.prod o.μ) (p.product.chart ⁻¹' C) = c.μ C

theorem measurePreserving [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace c.domain] [SFinite i.μ] [SFinite o.μ] (h : p.Calibrated) :
    MeasurePreserving p.product.chart (i.μ.prod o.μ) c.μ := by
  have := i.haar
  have := o.haar
  have := c.haar
  obtain ⟨C, hC, h₀, hfin, hvol⟩ := h
  exact p.product.measurePreserving i.μ o.μ c.μ C hC h₀ hfin hvol

end JacquetCoordinates

namespace Refinement

variable (S : Refinement D) (A : SmoothRep.{0,u,v} ℂ S.M)

/-- The ambient parabolic used by the Jacquet integral. -/
abbrev ambientParabolic : Parabolic G := ⟨S.P, S.M, S.N, S.split, S.closed⟩

/-- The parabolic seen inside the larger Levi. -/
abbrev innerParabolic : Parabolic L :=
  ⟨S.P.subgroupOf L, S.M.subgroupOf L, S.N.subgroupOf L, S.innerSplit,
    S.closed.preimage continuous_subtype_val⟩

/-- The same inducing representation on the subgroup copy of the Levi. -/
abbrev innerRep : Representation ℂ S.innerParabolic.M A :=
  (SmoothRep.pullback (subgroupOfContinuousEquiv S.levi_le) A).representation

/-- Correction for a right discrepancy in the representative. This includes
the normalized inducing character on the full parabolic. -/
def shiftFunctional (z : S.P) (ω : Module.Dual ℂ A) : Module.Dual ℂ A :=
  ω.comp (inducingRepresentation S.split S.closed A z⁻¹)

omit [MeasurableSpace G] in
@[simp] theorem shiftFunctional_one (ω : Module.Dual ℂ A) : S.shiftFunctional A 1 ω = ω := by
  rw [shiftFunctional, inv_one, map_one]
  rfl

omit [MeasurableSpace G] in
theorem shiftFunctional_eval (z : S.P) (ω : Module.Dual ℂ A) (f : S.direct A) (x : G) :
    ω (f.1.1 ((z : G)⁻¹ * x)) = S.shiftFunctional A z ω (f.1.1 x) :=
  congrArg ω (f.1.2 z⁻¹ x)

variable [SecondCountableTopology G]
  (p : JacquetCoordinates c o i) (hχ : p.Matches χ ψ) (z : S.P)
  (hw : c.long = o.long * (i.long : G) * z)
  (hl : D.half i.long = 1) (hi : Jacquet.Localization.IsLimitOfCompactSubgroups i.domain)

include hχ hw hl hi in
/-- Factorization of the scalar integrand, with the parabolic correction on
the inducing functional and the outer character factored off. -/
theorem jacquet_integrand [LocallyCompactSpace L] (ω : Module.Dual ℂ A) (f : S.direct A)
    (n : i.domain) (y : o.domain) :
    c.integrand χ S.ambientParabolic A.representation ω f (p.product.chart (n, y)) =
    i.integrand ψ S.innerParabolic (S.innerRep A) (S.shiftFunctional A z ω)
      (S.slice A (o.long⁻¹ * y) f) n * (χ (Subgroup.inclusion o.le y) : ℂ)⁻¹ := by
  have hn : D.half n.val = 1 := by
    obtain ⟨K, hK, hmem⟩ := hi {n} isCompact_singleton
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact closedHalfCharacter_eq_one_of_compact U L D.closedRadical D.split.levi_le_normalizer
      (i.domain.subtype.comp K.subtype) (continuous_subtype_val.comp continuous_subtype_val)
      ⟨n, hmem rfl⟩
  have hx := S.slice_eval A f (o.long⁻¹ * y) (i.long⁻¹ * n.val)
  rw [map_mul, map_inv, hl, hn, inv_one, one_mul, inv_one, one_smul] at hx
  unfold JacquetCell.integrand
  rw [p.character hχ, p.argument hw]
  change ω (f.1.1 ((z : G)⁻¹ * _)) * _ =
    S.shiftFunctional A z ω ((S.slice A (o.long⁻¹ * y) f).1.1 (i.long⁻¹ * n.val)) * _ * _
  rw [hx, Units.val_mul, mul_inv, mul_assoc, shiftFunctional_eval]

include hχ hw hl hi in
/-- The Jacquet formula in stages on a region of absolute convergence.
The equality of measures follows from the single calibration set. -/
theorem isOuterJacquet_of_jacquet [LocallyCompactSpace L] [BorelSpace G]
    [LocallyCompactSpace c.domain]
    [SFinite i.μ] [SFinite o.μ] (hvol : p.Calibrated)
    (ω : Module.Dual ℂ A) (Ω : S.inside A →ₗ[ℂ] ℂ) (Λ : S.direct A →ₗ[ℂ] ℂ)
    (hΩ : ∀ φ : S.inside A,
      i.HasIntegral ψ S.innerParabolic (S.innerRep A) (S.shiftFunctional A z ω) φ (Ω φ))
    (hΛ : ∀ f : S.direct A,
      c.HasIntegral χ S.ambientParabolic A.representation ω f (Λ f)) :
    IsOuterJacquet o.long (χ.comp (Subgroup.inclusion o.le)) o.μ Ω Λ := by
  intro f
  let : SecondCountableTopology o.domain :=
    TopologicalSpace.Subtype.secondCountableTopology (o.domain : Set G)
  let φ (y : o.domain) := S.slice A (o.long⁻¹ * y) f
  have h := p.product.integral_outer i.μ o.μ c.μ (p.measurePreserving hvol)
    (c.integrand χ S.ambientParabolic A.representation ω f)
    (fun n y => i.integrand ψ S.innerParabolic (S.innerRep A)
      (S.shiftFunctional A z ω) (φ y) n)
    (fun y => Ω (φ y)) (fun y => (χ (Subgroup.inclusion o.le y) : ℂ)⁻¹)
    (hΛ f).1 (S.jacquet_integrand A p hχ z hw hl hi ω f) (fun y => (hΩ (φ y)).2)
  exact ⟨h.1, h.2.trans (hΛ f).2⟩

end Refinement
end Langlands.Endoscopy.GenericIntertwining
