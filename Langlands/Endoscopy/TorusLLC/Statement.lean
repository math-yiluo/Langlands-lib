import Langlands.Endoscopy.TorusLLC.Reciprocity

/-! # The normalized local Langlands correspondence for tori: statements -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open Weil.Archimedean

/-- Local reciprocity for the actual local Weil group of a characteristic-zero
nonarchimedean local field: geometric reciprocity data exist and are unique, and they
are abelianization maps. -/
def NonarchReciprocityStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F],
    (∃! r : Reciprocity (nonarchProjection F), IsGeometricReciprocity F r) ∧
      ∀ r : Reciprocity (nonarchProjection F), IsGeometricReciprocity F r →
        IsWeilReciprocity (nonarchProjection F) r

/-- The explicit real and complex reciprocity data are abelianization maps. -/
def ArchimedeanReciprocityStatement : Prop :=
  IsWeilReciprocity MW.realWeilProjection realReciprocity ∧
    IsWeilReciprocity complexProjection complexReciprocity

/-- For every characteristic-zero nonarchimedean local field and geometric reciprocity
data, there is a unique normalized correspondence for all tori. -/
def NonarchTorusLLCStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (r : Reciprocity (nonarchProjection F)), IsGeometricReciprocity F r →
      ∃! L : Correspondence (nonarchProjection F), IsNormalizedTorusLLC (nonarchProjection F) r L

/-- The unique normalized correspondence for real tori. -/
def RealTorusLLCStatement : Prop :=
  ∃! L : Correspondence MW.realWeilProjection,
    IsNormalizedTorusLLC MW.realWeilProjection realReciprocity L

/-- The unique normalized correspondence for complex tori. -/
def ComplexTorusLLCStatement : Prop :=
  ∃! L : Correspondence complexProjection, IsNormalizedTorusLLC complexProjection complexReciprocity L

/-- The local Langlands correspondence for tori over characteristic-zero local fields,
with its reciprocity conventions. -/
def TorusLLCStatement : Prop :=
  NonarchReciprocityStatement ∧ ArchimedeanReciprocityStatement ∧ NonarchTorusLLCStatement ∧
    RealTorusLLCStatement ∧ ComplexTorusLLCStatement

universe u v

/-- The opposite convention by inversion: arithmetic reciprocity data are the inverses of
geometric ones, and a correspondence is normalized by reciprocity data exactly when its
inverse is normalized by the inverse data. -/
def OppositeConventionStatement : Prop :=
  (∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (r : Reciprocity (nonarchProjection F)),
      IsArithmeticReciprocity F r ↔ IsGeometricReciprocity F r.inv) ∧
    ∀ (F : Type u) [Field F] [TopologicalSpace F] [CharZero F] (W : Type v) [Group W]
      [TopologicalSpace W] (q : W →ₜ* Gal(AlgebraicClosure F/F)) (r : Reciprocity q)
      (L : Correspondence q),
      IsNormalizedTorusLLC q r L ↔ IsNormalizedTorusLLC q r.inv L.inv

end Langlands.Endoscopy.TorusLLC
