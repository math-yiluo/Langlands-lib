import Langlands.Endoscopy.Weighted.FacetMotion

/-! # Moving a fixed position into a maximal split apartment -/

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

local notation "Ω" => SeparableClosure F

/-- A rational isomorphism compares all geometric bounds at a pair of points
and realizes the given changes of rational graded coordinates. -/
structure Chart.ApartmentChange {C E : Chart R P} (f : C.Coordinates) (b : E.Coordinates)
    {t s : Transport R k} (v w : ToralPoint D ℚ) (e : E.G ≅ C.G)
    (τ : ∀ d, s.grade w d ≃+ t.grade v d) : Prop where
  bounds (d : ℚ) (X : Additive (lieKernel E.G Ω)) :
    C.splitBound v d (Lie.targetMapLinear e.hom Ω X) ↔ E.splitBound w d X
  lattice (d : ℚ) (X : RationalLie.Space E.G) :
    Lie.targetMapLinear e.hom F X ∈ f.lattice v d ↔ X ∈ b.lattice w d
  leading (d : ℚ) (X : b.lattice w d) (a : s.grade w d) : b.leading w d X = a.val →
    f.leading v d ⟨Lie.targetMapLinear e.hom F X.val, (lattice d X.val).mpr X.property⟩ =
      (τ d a).val

/-- Realize the prescribed graded change by a chart containing a maximal
split torus, with root vectors obtained from the prescribed words. -/
def Chart.HasApartment {C : Chart R P} (f : C.Coordinates) {t : Transport R k}
    (v : ToralPoint D ℚ) (s : Transport R k) (w : ToralPoint D ℚ) (W : Words R)
    (τ : ∀ d, s.grade w d ≃+ t.grade v d) : Prop :=
  ∃ (E : Chart R P) (b : E.Coordinates) (e : E.G ≅ C.G), E.MaxApartment ∧
    E.FromWords W ∧ E.Realizes s ∧ Chart.ApartmentChange f b v w e τ

/-- Simultaneous change of chart at a position, preserving tame root
 denominators when present. -/
def FacetApartmentStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q} (f : C.Coordinates) (b : E.Coordinates)
    {U : Set D.I} (W : Words U) (t : Transport R k),
    C.NormalizedBy W → E.NormalizedBy W → C.Realizes t → E.Realizes t →
  ∀ (v : ToralPoint D ℚ), t.Position v →
    ∃ (s : Transport R k) (w : ToralPoint D ℚ) (W' : Words R)
        (τ : ∀ d, s.grade w d ≃+ t.grade v d), s.Position w ∧
      ((∀ a : R, ¬ringChar k ∣ (v (D.datum.root a)).den) →
        ∀ a : R, ¬ringChar k ∣ (w (D.datum.root a)).den) ∧
      Chart.HasApartment f v s w W' τ ∧ Chart.HasApartment b v s w W' τ

end Langlands.Endoscopy.Weighted.Facet
