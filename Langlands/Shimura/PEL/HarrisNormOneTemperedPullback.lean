import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Langlands.Shimura.PEL.HarrisFiniteVectorsNontrivial

/-! # Pullback of a Hilbert action from the norm-one group -/

noncomputable section

open Algebra NumberField Langlands.Archimedean Langlands.FiniteVectors
open scoped Matrix

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

section SplitCentre

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ

/-- The homomorphism to the norm-one factor of the real split-centre decomposition. -/
def normOneProjection : G →* G₁ :=
  (MonoidHom.snd _ _).comp (splitCentreEquiv σ).symm.toMonoidHom

@[simp]
theorem normOneProjection_apply (g : G) : normOneProjection σ g = normalized σ g := rfl

@[simp]
theorem normOneProjection_normOne (g : G₁) : normOneProjection σ g.val = g := by
  have hg := normalized_scalarPoint_mul_normOne σ 1 g
  rwa [Subgroup.coe_one, map_one, one_mul] at hg

@[simp]
theorem normOneProjection_scalarPoint (r : positiveRealScalars) :
    normOneProjection σ (scalarPoint σ r.val) = 1 := by
  have hr := normalized_scalarPoint_mul_normOne σ r (1 : G₁)
  rwa [Subgroup.coe_one, mul_one] at hr

theorem normOneProjection_surjective : Function.Surjective (normOneProjection σ) :=
  fun g => ⟨g.val, normOneProjection_normOne σ g⟩

theorem continuous_normOneProjection [Module.Finite ℚ A] :
    Continuous (normOneProjection σ) :=
  continuous_normalized σ

/-- Normalization maps the real centre into the centre of the norm-one group. -/
def normOneCentreProjection : Subgroup.center G →* Subgroup.center G₁ :=
  ((normOneProjection σ).comp (Subgroup.center G).subtype).codRestrict (Subgroup.center G₁)
    fun z => Subgroup.map_center_le_center (f := normOneProjection σ)
      (normOneProjection_surjective σ) ⟨z.val, z.property, rfl⟩

@[simp]
theorem normOneCentreProjection_scalar (r : positiveRealScalars) :
    normOneCentreProjection σ (scalarCentral σ r.val) = 1 :=
  Subtype.ext (normOneProjection_scalarPoint σ r)

theorem continuous_normOneCentreProjection [Module.Finite ℚ A] :
    Continuous (normOneCentreProjection σ) :=
  ((continuous_normOneProjection σ).comp continuous_subtype_val).subtype_mk _

variable {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (π : normOne σ →* (V →L[ℂ] V))

theorem isContinuousRepresentation_comp_normOneProjection [Module.Finite ℚ A]
    (hπ : IsContinuousRepresentation π) :
    IsContinuousRepresentation (π.comp (normOneProjection σ)) :=
  hπ.comp (((continuous_normOneProjection σ).comp continuous_fst).prodMk continuous_snd)

theorem isTopologicallyIrreducible_comp_normOneProjection
    (hπ : IsTopologicallyIrreducible π) :
    IsTopologicallyIrreducible (π.comp (normOneProjection σ)) := by
  refine ⟨hπ.1, fun W hW hstable => hπ.2 W hW ?_⟩
  intro g w hw
  simpa only [MonoidHom.comp_apply, normOneProjection_normOne] using hstable g.val w hw

theorem hasCentralCharacter_comp_normOneProjection (χ : Subgroup.center G₁ →* ℂˣ)
    (hχ : ∀ (z : Subgroup.center G₁) (v : V), π z.val v = (χ z : ℂ) • v) :
    HasCentralCharacter σ (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
      (π.comp (normOneProjection σ))) (χ.comp (normOneCentreProjection σ)) :=
  fun z v => hχ (normOneCentreProjection σ z) v

end SplitCentre

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "K∞" => D.archimedeanCentralizer C

/-- The compact factor of the Harris stabilizer, viewed as a subgroup of the
norm-one group. -/
def normOneCompactStabilizer : Subgroup G₁ :=
  (K∞).comap (normOne σ).subtype

local notation "K₁" => normOneCompactStabilizer D C

/-- The inclusion of the compact factor into the full Harris stabilizer. -/
def normOneCompactInclusion : K₁ →* K∞ :=
  (normOne σ).subtype.comp (K₁).subtype |>.codRestrict K∞ fun k => k.property

/-- Removing the positive central scalar retracts the Harris stabilizer onto its
compact factor. -/
def normOneCompactProjection : K∞ →* K₁ :=
  ((normOneProjection σ).comp (K∞).subtype).codRestrict K₁
    fun k => normalized_mem_archimedeanCentralizer D C k.val k.property

@[simp]
theorem normOneCompactProjection_inclusion (k : K₁) :
    normOneCompactProjection D C (normOneCompactInclusion D C k) = k :=
  Subtype.ext (normOneProjection_normOne σ k.val)

theorem continuous_normOneCompactInclusion : Continuous (normOneCompactInclusion D C) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

variable {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (π : normOne D.rationalInvolution →* (V →L[ℂ] V))

/-- The norm-one Hilbert action restricted to the compact stabilizer. -/
abbrev normOneCompactAction : Representation ℂ K₁ V :=
  (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π).comp
    (Subgroup.subtype K₁)

/-- Compact finite vectors of a norm-one Hilbert action. -/
abbrev normOneCompactFinitePart : Subrepresentation (normOneCompactAction D C π) :=
  FiniteVectors.subrepresentation (normOneCompactAction D C π)

/-- Pullback preserves admissibility since intertwiners remain intertwiners on
the compact factor included in the full stabilizer. -/
theorem isAdmissible_comp_normOneProjection
    (hπ : Langlands.Archimedean.IsAdmissible π K₁) :
    Langlands.Archimedean.IsAdmissible (π.comp (normOneProjection σ)) K∞ := by
  intro d τ hτ
  let τ₁ := τ.comp (normOneCompactInclusion D C)
  have hτ₁ : Continuous τ₁ := hτ.comp (continuous_normOneCompactInclusion D C)
  let : FiniteDimensional ℂ (intertwiners π K₁ d τ₁) := hπ d τ₁ hτ₁
  have hle : intertwiners (π.comp (normOneProjection σ)) K∞ d τ ≤
      intertwiners π K₁ d τ₁ := by
    intro T hT k x
    have h := hT (normOneCompactInclusion D C k) x
    change T (τ₁ k *ᵥ x) = π (normOneProjection σ k.val.val) (T x) at h
    rwa [normOneProjection_normOne] at h
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- The compact orbit spans of a vector agree before and after pullback. -/
theorem orbitSpan_comp_normOneProjection (x : V) :
    orbitSpan ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
      (π.comp (normOneProjection σ))).comp (K∞).subtype) x =
      orbitSpan (normOneCompactAction D C π) x := by
  have hsurj : Function.Surjective (normOneCompactProjection D C) :=
    fun k => ⟨normOneCompactInclusion D C k, normOneCompactProjection_inclusion D C k⟩
  change Submodule.span ℂ (Set.range ((fun k : K₁ => π k.val x) ∘
    normOneCompactProjection D C)) = Submodule.span ℂ (Set.range (fun k : K₁ => π k.val x))
  rw [hsurj.range_comp]

/-- The stabilizer finite-vector submodule of the pullback action. -/
abbrev normOnePullbackCompactFinitePart :=
  FiniteVectors.subrepresentation ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
    (π.comp (normOneProjection σ))).comp (K∞).subtype)

/-- The pullback and the norm-one action have the same finite-vector submodule. -/
theorem finitePart_toSubmodule_comp_normOneProjection :
    (normOnePullbackCompactFinitePart D C π).toSubmodule =
      (normOneCompactFinitePart D C π).toSubmodule := by
  ext x
  exact Iff.of_eq (congrArg (fun S : Submodule ℂ V => FiniteDimensional ℂ S)
    (orbitSpan_comp_normOneProjection D C π x))

/-- An extended realization has the same finite-vector submodule as the
norm-one action. -/
theorem RealRepresentation.finitePart_toSubmodule_of_normOnePullback
    (P : RealRepresentation.{u,v,w,h} D C)
    (π : G₁ →* (P.Space →L[ℂ] P.Space))
    (hP : P.action = π.comp (normOneProjection σ)) :
    P.finitePart.toSubmodule = (normOneCompactFinitePart D C π).toSubmodule := by
  change (FiniteVectors.subrepresentation ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
    P.action).comp (K∞).subtype)).toSubmodule = _
  rw [hP]
  exact finitePart_toSubmodule_comp_normOneProjection D C π

end Langlands.Shimura.KottwitzReal
