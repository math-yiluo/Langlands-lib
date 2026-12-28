import Langlands.Stabilization.Geometric.CentralShiftDescent
import Langlands.Stabilization.Geometric.SimultaneousGeometricComparison

/-! # Hecke realization of a solution with compatible central shifts -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r s z

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F]

section Quotient

variable {G : GlobalKGroup F} {V : Finset (Place F)}

/-- A presentation with the given torus as kernel. Both hypotheses refer to
this very presentation of the semisimple classes. -/
inductive Descent.QuotientInputs (Q : GlobalCentre G) :
    {Z : GlobalCentralTorus G} → {ζ : Z.Character} → {T : GeometricTests ζ V} →
    {D : DistributionBasis ζ V T} → CoefficientFamilies.{u,v,w,r} D → Prop where
  | ofExtension {Gq : GlobalKGroup F} (q : GlobalCentralExtension G Gq)
      {ζ : q.globalKernel.Character} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
      {C : CoefficientFamilies.{u,v,w,r} D} (B : BoundedOrigins q C Q)
      (hn : NoncentralComparison q C) : QuotientInputs Q C

theorem Descent.QuotientInputs.descent [DecidableEq (Place F)]
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ V}
    {D : DistributionBasis ζ V T} {C : CoefficientFamilies.{u,v,w,r} D}
    {Q : GlobalCentre G} {hT : Q.TranslationInvariant Z V T.space}
    (U : QuotientInputs Q C) (N : D.CentralNormalization Q hT)
    (K : C.ShiftCovariance N.jordan) (H : C.CentralSources Q hT)
    (P : C.proper.Matches) (hC : C.EllipticInputs) :
    C.InvariantDescent N.jordan ∧ ∀ h, C.StableDescent N.jordan h := by
  cases U with
  | ofExtension q B hn => exact K.descent N H P hC B hn

end Quotient

namespace CoefficientSystem.Resolved

variable {C : CoefficientSystem.{u,v,w,r} F} (X : C.Resolved)
    {A : CoefficientCase.{u,v,w,r} F}

theorem setting_mem (ha : A ∈ X.cases) : A.setting ∈ C.settings := by
  obtain ⟨i,rfl⟩ := ha
  exact i.property

/-- The family in a case is the one evaluated at its underlying setting. -/
theorem families_eq (ha : A ∈ X.cases) :
    C.families ⟨A.setting,X.setting_mem ha⟩ (X.b _) = A.C := by
  obtain ⟨i,rfl⟩ := ha
  rfl

/-- Inputs on the tests and coefficient recursion, including the
archimedean level. -/
structure ShiftInputs (R : C.EllipticShifts) (ha : A ∈ X.cases) where
  hecke : A.T.IsHecke
  Q : GlobalCentre A.G
  unramified : A.ζ.TrivialOnBoundedOutside A.V
  normalization : A.G.toMultipleGroup.IsQuasiSplit → A.D.RegularNormalization
  basis : A.G.toMultipleGroup.IsQuasiSplit → A.D.RegularStableBasis
  realizes : R.Realizes ⟨A.setting,X.setting_mem ha⟩ (hecke.translation Q)
  sources : A.C.CentralSources Q (hecke.translation Q)
  transfer : A.C.proper.Matches
  quotient : QuotientInputs Q A.C

namespace ShiftInputs

variable {X} {R : C.EllipticShifts} {ha : A ∈ X.cases} (H : X.ShiftInputs R ha)

theorem covariance : A.C.ShiftCovariance H.realizes.normalization.jordan := by
  have h := H.realizes.covariance X.solves
  rwa [X.families_eq ha] at h

variable [DecidableEq (Place F)]

def inputs : A.HeckeInputs where
  hecke := H.hecke
  Q := H.Q
  unramified := H.unramified
  J := H.realizes.normalization.jordan
  normalization := H.normalization
  basis := H.basis
  invariant := (H.quotient.descent _ H.covariance H.sources H.transfer (X.elliptic ha)).1
  stable := (H.quotient.descent _ H.covariance H.sources H.transfer (X.elliptic ha)).2

end ShiftInputs

variable [DecidableEq (Place F)]

/-- Independent finite-place data. The translation laws and proper matching
are supplied by the common system of shifts and source hypotheses. -/
structure FiniteExpansions (A : CoefficientCase.{u,v,w,r} F) where
  L : OrbitalLevis A
  W : L.WeylOrders
  formula : ∀ a, A.D.admissibleΓ a → L.equalLevel.FormulaAt W a
  globalImage : ∀ p (x : A.C.proper.Fibre p), A.C.lower .orbital x.val.1 ≠ 0 →
    A.ζ.GlobalPart A.V p
  target : ∀ p (x : A.C.proper.Fibre p), A.C.lower .elliptic x.val.1 ≠ 0 →
    A.D.admissibleΔE ⟨p,x.val.2⟩
  T : GeometricTrace A
  levi : GeometricLeviExpansion.{u,v,w,r,s} L
  P : levi.ParabolicData
  expansions : P.ExpansionInputs T X
  weighted : P.LocalInputs
  discrete : GeometricTrace.DiscreteData.{u,v,w,r,z} T

variable {X} {R : C.EllipticShifts}

def FiniteExpansions.traceInputs (E : X.FiniteExpansions A)
    {ha : A ∈ X.cases} (H : X.ShiftInputs R ha) : X.FiniteTraceInputs A H.inputs where
  L := E.L
  W := E.W
  formula := E.formula
  transfer := H.transfer
  globalImage := E.globalImage
  target := E.target
  translate x _ h := (H.realizes.normalization.translate_ΓEell_iff x H.sources H.transfer h.2).mpr h.1
  translateE _ x _ h :=
    (H.realizes.normalization.translate_ΔEell_iff x H.sources H.transfer h.2).mpr h.1
  T := E.T
  levi := E.levi
  P := E.P
  expansions := E.expansions
  weighted := E.weighted
  discrete := E.discrete

variable (H : ∀ {A} (ha : A ∈ X.cases), X.ShiftInputs R ha)
    (E : ∀ {A}, A ∈ X.cases → (∃ q : FinitePlace F, Sum.inr q ∈ A.V) →
      X.FiniteExpansions.{u,v,w,r,s,z} A)

def shiftRealization : X.HeckeRealization :=
  X.heckeRealization (fun ha => (H ha).inputs) (fun ha hq => (E ha hq).traceInputs (H ha))

namespace RawFamilies

variable {P : X.RawFamilies} {hl : UnipotentRawLiftsStatement.{u,v,w,r,u}}
    {hr : UnipotentRestrictionStatement.{u,v,w,r,u,u}}

/-- The same solution supplies the shifts for every case used in the
finite-place comparison and in the return to the archimedean set. -/
theorem ArchimedeanIntervals.simultaneous_of_shifts
    (hc : ConjugacyMeasureStatement.{u})
    (hm : UnipotentInducedMeasureStatement.{u,v,w,r,u})
    (hint : UnipotentInterpolationStatement.{u,u,u})
    (I : P.ArchimedeanIntervals hl hr)
    (U : (I.family (shiftRealization H E)).HasClasses unipotentInduction) (hs : C.Inputs) :
    (∃! b, C.IsSolution b) ∧ ∀ b, C.IsSolution b → ∀ i : ↥C.settings,
      (C.families i (b i)).UnipotentComparison ∧ (C.families i (b i)).EllipticComparison :=
  I.simultaneous (fun ha => (H ha).inputs) (fun ha hq => (E ha hq).traceInputs (H ha)) hc hm hint U hs

end RawFamilies
end CoefficientSystem.Resolved
end Langlands.Stabilization.Geometric
