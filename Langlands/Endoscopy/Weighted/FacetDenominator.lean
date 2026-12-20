import Langlands.Endoscopy.Weighted.FacetReduction

/-! # Uniform discreteness of the valuation bounds for a split chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard
universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- The actions on the whole character lattice form a finite subgroup. -/
def WeightImageStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {t : Transport R k},
    C.Realizes t → ∃ H : Subgroup (D.X ≃ₗ[ℤ] D.X),
      (H : Set _) = Set.range t.weight ∧ Finite H

/-- One prime-to-residue-characteristic denominator works for all finite
valuations of the coefficients of rational vectors, and for all shifts. -/
def DenominatorStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {t : Transport R k},
    C.Realizes t → ∀ f : C.Coordinates, ∃ e : ℕ, 0 < e ∧ ¬ ringChar k ∣ e ∧
      (∀ τ a, ∃ n : ℤ, t.shift τ a * e = n) ∧
      (∀ X χ (s : ℚ), P.graded.val ((f.coords X).1 χ) = s → ∃ n : ℤ, s * e = n) ∧
      (∀ X a (s : ℚ), P.graded.val ((f.coords X).2 a) = s → ∃ n : ℤ, s * e = n)

end Langlands.Endoscopy.Weighted.Facet
