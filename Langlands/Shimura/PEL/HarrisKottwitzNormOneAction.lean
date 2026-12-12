import Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence
import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction

/-! # Restriction and extension of the Harris packet action -/

noncomputable section

open NumberField Algebra MeasureTheory
open scoped InnerProductSpace ENNReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

section Extension

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
  {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "G" => σ.Points ℝ
local notation "G₁" => ↥(normOne σ)
local notation "End" => (V →L[ℂ] V)
local notation "asLinear" => ContinuousLinearMap.toLinearMapRingHom.toMonoidHom

private def scalarCentralHom : ℝˣ →* Subgroup.center G where
  toFun := scalarCentral σ
  map_one' := Subtype.ext (map_one (scalarPoint σ))
  map_mul' r s := Subtype.ext (map_mul (scalarPoint σ) r s)

/-- Extend a norm-one action with the specified scalar action of the positive split centre. -/
def extendNormOneAction (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* End) : G →* End :=
  let e := (splitCentreEquiv σ).symm.toMonoidHom
  let c := χ.comp ((scalarCentralHom σ).comp positiveRealScalars.subtype)
  { toFun := fun g => (c (e g).1 : ℂ) • π (e g).2
    map_one' := by simp
    map_mul' g g' := by
      simp only [map_mul, Prod.fst_mul, Prod.snd_mul, Units.val_mul, smul_mul_smul_comm] }

theorem extendNormOneAction_apply (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* End) (g : G) :
    extendNormOneAction σ χ π g = (χ (scalarCentral σ (scale σ g)) : ℂ) • π (normalized σ g) :=
  rfl

@[simp] theorem extendNormOneAction_apply_normOne (χ : Subgroup.center G →* ℂˣ)
    (π : G₁ →* End) (g : G₁) : extendNormOneAction σ χ π g.val = π g := by
  have hn := normalized_scalarPoint_mul_normOne σ 1 g
  change normalized σ (scalarPoint σ 1 * g.val) = g at hn
  rw [map_one, one_mul] at hn
  rw [extendNormOneAction_apply, scale_normOne, hn,
    show scalarCentral σ 1 = 1 from (scalarCentralHom σ).map_one, map_one, Units.val_one, one_smul]

theorem extendNormOneAction_eq (π : G →* End) {χ : Subgroup.center G →* ℂˣ}
    (hχ : HasCentralCharacter σ ((asLinear).comp π) χ) :
    extendNormOneAction σ χ (π.comp (normOne σ).subtype) = π := by
  ext g x
  rw [extendNormOneAction_apply]
  change (χ (scalarCentral σ (scale σ g)) : ℂ) • π (normalized σ g).val x = π g x
  calc
    _ = π (scalarPoint σ (scale σ g) * (normalized σ g).val) x := by
      rw [map_mul]
      exact (hχ (scalarCentral σ (scale σ g)) _).symm
    _ = π g x := by rw [scalarPoint_mul_normalized]

theorem isContinuousRepresentation_extendNormOneAction [Module.Finite ℚ A]
    {χ : Subgroup.center G →* ℂˣ} (hχ : Continuous χ)
    {π : G₁ →* End} (hπ : Langlands.Archimedean.IsContinuousRepresentation π) :
    Langlands.Archimedean.IsContinuousRepresentation (extendNormOneAction σ χ π) := by
  have hc : Continuous (scalarCentral σ) := (continuous_scalarPoint σ).subtype_mk _
  change Continuous fun p : G × V => extendNormOneAction σ χ π p.1 p.2
  simp only [extendNormOneAction_apply, smul_apply]
  exact (Units.continuous_val.comp
    (hχ.comp (hc.comp ((continuous_scale σ).comp continuous_fst)))).smul
    (hπ.comp (((continuous_normalized σ).comp continuous_fst).prodMk continuous_snd))

theorem isTopologicallyIrreducible_extendNormOneAction_iff
    (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* End) :
    Langlands.Archimedean.IsTopologicallyIrreducible (extendNormOneAction σ χ π) ↔
      Langlands.Archimedean.IsTopologicallyIrreducible π := by
  constructor
  · intro h
    refine ⟨h.1, fun U hU hstable => h.2 U hU ?_⟩
    intro g x hx
    rw [extendNormOneAction_apply, smul_apply]
    exact U.smul_mem _ (hstable (normalized σ g) x hx)
  · intro h
    refine ⟨h.1, fun U hU hstable => h.2 U hU ?_⟩
    intro g x hx
    simpa only [extendNormOneAction_apply_normOne] using hstable g.val x hx

/-- The extension has the prescribed full central character if its restriction
has that character on the intersection of the centre with the norm-one group. -/
theorem hasCentralCharacter_extendNormOneAction_iff
    (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* End) :
    HasCentralCharacter σ ((asLinear).comp (extendNormOneAction σ χ π)) χ ↔
      ∀ (z : Subgroup.center G) (hz : z.val ∈ normOne σ) (x : V),
        π ⟨z.val, hz⟩ x = (χ z : ℂ) • x := by
  constructor
  · intro h z hz x
    have he : extendNormOneAction σ χ π z.val x = (χ z : ℂ) • x := h z x
    exact (congrArg (fun T : End => T x)
      (extendNormOneAction_apply_normOne σ χ π ⟨z.val, hz⟩)).symm.trans he
  · intro h z x
    let c := scalarCentral σ (scale σ z.val)
    have hz : (c⁻¹ * z : Subgroup.center G).val ∈ normOne σ :=
      (normalized σ z.val).property
    have he : (⟨(c⁻¹ * z : Subgroup.center G).val, hz⟩ : G₁) = normalized σ z.val := rfl
    change extendNormOneAction σ χ π z.val x = (χ z : ℂ) • x
    rw [extendNormOneAction_apply, smul_apply, ← he, h, smul_smul,
      ← Units.val_mul, ← map_mul, mul_inv_cancel_left]

/-- Restriction and extension for continuous irreducible actions at a fixed central character. -/
def NormOneActionExtensionStatement [Module.Finite ℚ A] (χ : Subgroup.center G →* ℂˣ) : Prop :=
  (∀ π : G →* End, HasCentralCharacter σ ((asLinear).comp π) χ →
    extendNormOneAction σ χ (π.comp (normOne σ).subtype) = π) ∧
  ∀ π : G₁ →* End,
    (extendNormOneAction σ χ π).comp (normOne σ).subtype = π ∧
    (Continuous χ → Langlands.Archimedean.IsContinuousRepresentation π →
      Langlands.Archimedean.IsContinuousRepresentation (extendNormOneAction σ χ π)) ∧
    (Langlands.Archimedean.IsTopologicallyIrreducible (extendNormOneAction σ χ π) ↔
      Langlands.Archimedean.IsTopologicallyIrreducible π) ∧
    (HasCentralCharacter σ ((asLinear).comp (extendNormOneAction σ χ π)) χ ↔
      ∀ (z : Subgroup.center G) (hz : z.val ∈ normOne σ) (x : V),
        π ⟨z.val, hz⟩ x = (χ z : ℂ) • x)

theorem normOneActionExtension [Module.Finite ℚ A] (χ : Subgroup.center G →* ℂˣ) :
    NormOneActionExtensionStatement (V := V) σ χ := by
  refine ⟨fun π hχ => extendNormOneAction_eq σ π hχ, fun π => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact MonoidHom.ext (extendNormOneAction_apply_normOne σ χ π)
  · exact fun hχ hπ => isContinuousRepresentation_extendNormOneAction σ hχ hπ
  · exact isTopologicallyIrreducible_extendNormOneAction_iff σ χ π
  · exact hasCentralCharacter_extendNormOneAction_iff σ χ π

end Extension

section HarrisPacket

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
local notation "G₁" => ↥(normOne σ)
local notation "K" => D.archimedeanCentralizer C

/-- The real archimedean stabilizer inside the norm-one group. -/
def normOneStabilizer : Subgroup G₁ :=
  (K).comap (normOne σ).subtype

namespace RealRepresentation

variable {D C} (P : RealRepresentation.{u,v,w,h} D C)

/-- The stabilizer action obtained by restricting the real action to norm one. -/
abbrev normOneStabilizerAction : Representation ℂ (normOneStabilizer D C) P.Space :=
  P.linearAction.comp ((normOne σ).subtype.comp (normOneStabilizer D C).subtype)

/-- The spans of the orbit under the full stabilizer and under its norm-one part coincide
when the split centre acts by a scalar. -/
theorem orbitSpan_normOne_eq {χ : Subgroup.center G →* ℂˣ}
    (hχ : HasCentralCharacter σ P.linearAction χ) (x : P.Space) :
    FiniteVectors.orbitSpan P.normOneStabilizerAction x =
      FiniteVectors.orbitSpan (P.linearAction.comp (K).subtype) x := by
  refine le_antisymm ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact FiniteVectors.action_mem_orbitSpan _ (⟨k.val.val, k.property⟩ : K) x
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    let r : positiveRealScalars := ⟨scale σ k.val, scale_mem_positiveRealScalars σ k.val⟩
    have hr : scalarPoint σ (scale σ k.val) ∈ K :=
      (D.positiveRealScalarStabilizer C r).property
    let a : normOneStabilizer D C :=
      ⟨normalized σ k.val, (K).mul_mem ((K).inv_mem hr) k.property⟩
    change P.action k.val x ∈ _
    rw [← scalarPoint_mul_normalized σ k.val, map_mul]
    let z := scalarCentral σ (scale σ k.val)
    change P.action z.val (P.action a.val.val x) ∈ _
    rw [show P.action z.val (P.action a.val.val x) = (χ z : ℂ) • P.action a.val.val x
      from hχ z _]
    exact Submodule.smul_mem _ _ (FiniteVectors.action_mem_orbitSpan _ a x)

/-- The full stabilizer and its norm-one part have the same finite vectors. -/
theorem isFiniteVector_normOne_iff {χ : Subgroup.center G →* ℂˣ}
    (hχ : HasCentralCharacter σ P.linearAction χ) (x : P.Space) :
    FiniteVectors.IsFiniteVector P.normOneStabilizerAction x ↔
      x ∈ P.finitePart.toSubmodule := by
  change Module.Finite ℂ (FiniteVectors.orbitSpan P.normOneStabilizerAction x) ↔
    Module.Finite ℂ (FiniteVectors.orbitSpan (P.linearAction.comp (K).subtype) x)
  rw [P.orbitSpan_normOne_eq hχ x]

/-- The coefficient test for discrete series can use the finite vectors of the
norm-one stabilizer action. -/
theorem isDiscreteSeries_iff_normOne {χ : Subgroup.center G →* ℂˣ}
    (hχ : HasCentralCharacter σ P.linearAction χ) (μ : Measure G₁) :
    P.IsDiscreteSeries μ ↔ P.IsUnitaryOnNormOne ∧ ∀ x y : P.Space,
      FiniteVectors.IsFiniteVector P.normOneStabilizerAction x →
      FiniteVectors.IsFiniteVector P.normOneStabilizerAction y →
      MemLp (fun g : G₁ => ⟪x, P.action g.val y⟫_ℂ) 2 μ := by
  apply and_congr Iff.rfl
  constructor
  · intro h x y hx hy
    exact h ⟨x, (P.isFiniteVector_normOne_iff hχ x).mp hx⟩
      ⟨y, (P.isFiniteVector_normOne_iff hχ y).mp hy⟩
  · intro h x y
    exact h x y ((P.isFiniteVector_normOne_iff hχ x).mpr x.property)
      ((P.isFiniteVector_normOne_iff hχ y).mpr y.property)

end RealRepresentation

end HarrisPacket

end Langlands.Shimura.KottwitzReal
