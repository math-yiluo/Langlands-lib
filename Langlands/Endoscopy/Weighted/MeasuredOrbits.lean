import Langlands.Endoscopy.Weighted.OrbitalCellLabels

/-! # Products of measured chamber orbits -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory Langlands.GroupoidCardinality Langlands.Ngo.Nonstandard
open GMFamily MeasureTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000
universe u v w x y t s

namespace HeightBlock.ChamberCells
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{u,v,w} a} (A : B.ChamberCells R)

/-- An orbit for each cell, with the given scalar converting its groupoid mass
into the integrated cell density. -/
structure MeasuredOrbits (C : Type t) [Category.{s} C] (d : ℂ) extends OrbitCells C A.CellIndex where
  count : ∀ z, (1 : ℂ) / Nat.card (rep z ⟶ rep z) * d = A.mass z.1 z.2

namespace MeasuredOrbits
variable {A} {C D : Type*} [Category C] [Category D] {d : ℂ} (T : A.MeasuredOrbits C d)

/-- Convert a formula for full fibre masses into representative denominators. -/
def ofFibreMass [IsGroupoid C] (O : OrbitCells C A.CellIndex)
    (h : ∀ z, ∃ hf : IsFinite (PointFibres.fibre O.label z).FullSubcategory,
      stableCard hf * d = A.mass z.1 z.2) : A.MeasuredOrbits C d where
  toOrbitCells := O
  count z := by
    obtain ⟨hf,hs⟩ := O.single z
    obtain ⟨hf',hm⟩ := h z
    rw [← hs]
    exact hm

/-- A cardinality formula in the full fibre of the invariant label. -/
theorem fibre_mass [IsGroupoid C] (z : A.CellIndex) :
    ∃ h : IsFinite (PointFibres.fibre T.label z).FullSubcategory,
      stableCard h * d = A.mass z.1 z.2 := by
  obtain ⟨h,hh⟩ := T.single z
  exact ⟨h, by rw [hh]; exact T.count z⟩

theorem normalized [IsGroupoid C] (n : ℕ) (b : ℂ) (q r : ℕ)
    (hn : (n : ℂ) = b * (q : ℂ)^r * d) :
    ∃ hf : ∀ z, IsFinite (PointFibres.fibre T.label z).FullSubcategory,
      ∀ z, (n : ℂ) * stableCard (hf z) = b * (q : ℂ)^r * A.mass z.1 z.2 := by
  choose hf hmass using T.fibre_mass
  refine ⟨hf, fun z => ?_⟩
  rw [hn, ← hmass z]
  ring

/-- Transport the representatives and their automorphism denominators. -/
def map (e : C ≌ D) : A.MeasuredOrbits D d where
  rep z := e.functor.obj (T.rep z)
  cover y := by
    obtain ⟨i,⟨f⟩⟩ := T.cover (e.inverse.obj y)
    exact ⟨i,⟨(e.counitIso.app y).inv ≫ e.functor.map f⟩⟩
  separate i j f := T.separate i j (e.functor.preimage f)
  positive z := by
    rw [← Nat.card_congr (e.fullyFaithfulFunctor.homEquiv (X := T.rep z) (Y := T.rep z))]
    exact T.positive z
  count z := by
    rw [← Nat.card_congr (e.fullyFaithfulFunctor.homEquiv (X := T.rep z) (Y := T.rep z))]
    exact T.count z

/-- Restricting the height functions leaves the measured orbits unchanged. -/
def restrict {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {a' : Submodule ℝ E'} {R' : Finset E'}
    (L : ChamberRestriction R' a' R a) (m : ℝ) : (A.restrict L m).MeasuredOrbits C d :=
  ⟨T.toOrbitCells,T.count⟩

def based (P : parabolics R a) : (A.based P).MeasuredOrbits C d :=
  ⟨T.toOrbitCells,T.count⟩

/-- A product of cells has the product measure and the product of the
representative automorphism groups. -/
def product {B' : HeightBlock.{u,x,y} a} {A' : B'.ChamberCells R} {d' : ℂ}
    (T' : A'.MeasuredOrbits D d') (hs : ∀ c, SFinite (B'.ν c)) :
    (A.product A' hs).MeasuredOrbits (C × D) (d * d') where
  rep z := (T.rep ⟨z.1.1,z.2.1⟩,T'.rep ⟨z.1.2,z.2.2⟩)
  cover y := by
    obtain ⟨i,⟨f⟩⟩ := T.cover y.1
    obtain ⟨j,⟨g⟩⟩ := T'.cover y.2
    exact ⟨⟨(i.1,j.1),i.2,j.2⟩,⟨(f,g)⟩⟩
  separate i j f := by
    let combine : A.CellIndex → A'.CellIndex → (A.product A' hs).CellIndex :=
      fun p q => ⟨(p.1,q.1),p.2,q.2⟩
    exact congrArg₂ combine (T.separate _ _ f.1) (T'.separate _ _ f.2)
  positive z := by
    let i : A.CellIndex := ⟨z.1.1,z.2.1⟩
    let j : A'.CellIndex := ⟨z.1.2,z.2.2⟩
    change 0 < Nat.card ((T.rep i ⟶ T.rep i) × (T'.rep j ⟶ T'.rep j))
    rw [Nat.card_prod]
    exact Nat.mul_pos (T.positive i) (T'.positive j)
  count z := by
    let i : A.CellIndex := ⟨z.1.1,z.2.1⟩
    let j : A'.CellIndex := ⟨z.1.2,z.2.2⟩
    have := hs j.1
    have hm : (A.product A' hs).mass z.1 z.2 = A.mass i.1 i.2 * A'.mass j.1 j.2 := by
      simp only [mass, ChamberCells.product, HeightBlock.product, measureReal_def,
        Measure.prod_prod, ENNReal.toReal_mul, Complex.ofReal_mul, i, j]
      ring
    change (1 : ℂ) / Nat.card ((T.rep i ⟶ T.rep i) × (T'.rep j ⟶ T'.rep j)) * _ = _
    rw [hm, ← T.count i, ← T'.count j, Nat.card_prod, Nat.cast_mul, one_div, one_div, one_div,
      mul_inv_rev]
    ring

/-- The unit of a product of places. -/
def point (a : Submodule ℝ E) (R : Finset E) (z : ℂ) :
    (ChamberCells.point.{u,v,w} a R z).MeasuredOrbits (Discrete Unit) z where
  rep _ := Discrete.mk ()
  cover y := ⟨⟨PUnit.unit,PUnit.unit⟩,⟨eqToHom (Subsingleton.elim _ _)⟩⟩
  separate := by rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩ _; rfl
  positive _ := by exact Nat.card_pos
  count _ := by
    have h : Nat.card (Discrete.mk () ⟶ Discrete.mk ()) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨𝟙 _⟩⟩
    rw [h]
    simp [mass, ChamberCells.point, HeightBlock.point, measureReal_def]

end MeasuredOrbits
end HeightBlock.ChamberCells

namespace LocalLieFamily
open GroupScheme Nonstandard InvariantCut MulAction StableOrbit Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped ValuativeRel RationalLie CategoryTheory.MonObj
attribute [local instance] actualDescentPointTop descentPointGroup actualDescentLieTop
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (x : RegularParameter π ρ S)
    {P M : Type*} [Group P] [MulAction P M] {σ : P ≃* P} {τ : M ≃ M}
    (he : ∀ h m, τ (h • m) = σ h • τ m) (p : LeviClasses (U.y x) → P)

local notation "X₀" => U.family.data x

/-- A common kernel volume and constant coefficient give a single conversion
factor for every cell. -/
theorem measuredOrbits (hs : U.Standard) (vol : ℝ) (hv : vol ≠ 0)
    (χ : LeviClasses (U.y x) → ℂ) (d : ℂ)
    (hd : ∀ c, χ c * (U.halfDensity x : ℂ) = vol * d)
    (hp : ∀ y : TwistedGroupoid σ τ he, ∃! c, twistClass σ τ he (p c) y)
    (hm : ∀ c, IsOrbitalModel σ τ (p c) ((X₀).point c) (U.localCompact x).toSubgroup
      (RationalLie.lattice C.B) (X₀).dg vol ((U.family.measures x).ν c)) :
    ∃ T : (U.localCells x χ).MeasuredOrbits (TwistedGroupoid σ τ he) d,
      ∀ z, (T.rep z).back.twist = p z.1 := by
  obtain ⟨O,ho,hc⟩ := U.orbitalCells x χ he p hs vol hp hm
  refine ⟨HeightBlock.ChamberCells.MeasuredOrbits.ofFibreMass O ?_, ho⟩
  intro z
  obtain ⟨h,_,hc⟩ := hc z
  rw [hd, mul_left_comm] at hc
  exact ⟨h,mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hv) hc⟩

end LocalLieFamily
end Langlands.Endoscopy.Weighted
