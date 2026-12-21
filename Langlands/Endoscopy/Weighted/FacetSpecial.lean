import Langlands.Endoscopy.Weighted.FacetMotion
import Langlands.Endoscopy.Weighted.FacetFixed

/-! # Common special positions for paired maximal split apartments -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

theorem Chart.Special.maxApartment {C : Chart R P} {v : ToralPoint D ℚ}
    (h : C.Special v) : C.MaxApartment := by
  obtain ⟨T, hT, a, hmax, hsub, _⟩ := h
  exact ⟨T, hT, a, hmax, hsub⟩

/-- A common special position with tame coordinates and integral models for
its full rational fixers in the two groups. -/
def FacetSpecialStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q}
    {U : Set D.I} (W : Words U) (t : Transport R k),
    C.NormalizedBy W → E.NormalizedBy W → C.Realizes t → E.Realizes t →
    C.MaxApartment → E.MaxApartment →
    ∃ v₀ : ToralPoint D ℚ, t.Admissible v₀ 0 ∧ Nonempty (C.Base v₀) ∧ Nonempty (E.Base v₀)

end Langlands.Endoscopy.Weighted.Facet
