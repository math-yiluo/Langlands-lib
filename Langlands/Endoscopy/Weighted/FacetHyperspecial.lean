import Langlands.Endoscopy.Weighted.FacetUnramified
import Langlands.Endoscopy.Weighted.FacetFixer

/-! # The integral lattice and special base of the unramified test chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] affineBaseChange

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}

local notation "K" => SeparableClosure F

/-- A primitive ambient pinning in a possibly different chamber of the
original torus. The map from the geometric Levi torus records the torus
identification without imposing any choice of Levi simple roots. -/
structure TestPinning (C : LocalLevi π ρ S) where
  p : GaloisPinningData F K C.G
  L : LeviCoordinates p.toSplitPinning D Set.univ
  m : KostantRootMaps p.toSplitPinning (fun _ => 1)
  compatible : RationalKostant.Compatible π ρ p L
  torus : C.P.toSplitPinning.torus ⟶ p.toSplitPinning.torus
  commutes : C.P.toSplitPinning.inclusion ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map C.i =
    CommGroupScheme.groupHom torus ≫ p.toSplitPinning.inclusion
  primitive (a : p.base.support) : C.Primitive
    (Lie.kernelBaseChangeLinearEquiv F K C.G K (p.pinning.rootVector a))

/-- A single integral group already has such a pinning. -/
def TestPinning.original (C : LocalLevi π ρ S) (hC : C.Integral) : TestPinning C where
  p := C.Q
  L := C.A
  m := (pinnedCell K _ C.Q.toSplitPinning C.weylG (fun _ => 1) (by simp)).1.some
  compatible := C.ambient
  torus := (CommGroupScheme.baseChange (algebraBaseMap F K)).map C.torus.hom
  commutes := by
    have h := congrArg (GroupScheme.baseChange (algebraBaseMap F K)).map C.commutes
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  primitive := hC.ambient

/-- Use the origin even when the orbital representative requires another chart. -/
def TestPinning.data {C : LocalLevi π ρ S} (a : TestPinning C) (P : TameGrading B) :
    PinnedData (Set.univ : Set D.I) P where
  G := C.G
  redG := C.redG
  p := a.p
  L := a.L
  g := 1
  m := a.m

theorem TestPinning.original_data (C : LocalLevi π ρ S) (hC : C.Integral) :
    (TestPinning.original C hC).data P = testData P C := rfl

/-- Integral expansion at zero and valuation-zero action on the root lines. -/
def TestLatticeStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    ∀ C : LocalLevi π ρ S, C.Integral →
    ∀ (a : TestPinning C) {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w),
      (∀ f : e.chart.Coordinates,
        (f.lattice 0 0 : Set (RationalLie.Space e.chart.G)) = RationalLie.lattice C.B) ∧
      ∀ t, e.chart.Realizes t → ∀ τ a, t.shift τ a = 0

/-- The full height-zero fixer is precisely the model subgroup. -/
def TestFixerStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    ∀ C : LocalLevi π ρ S, C.Integral →
    ∀ (a : TestPinning C) {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w),
      ∀ g, g ∈ C.B.integralPoints ↔ e.chart.Fixes 0 g

/-- The origin is special for the apartment of the original torus. -/
def TestSpecialStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    ∀ C : LocalLevi π ρ S, C.Integral →
    ∀ (a : TestPinning C) {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w),
      e.chart.Special 0


variable {N : ℕ} {w : Words (Set.univ : Set D.I)} {t : Transport (Set.univ : Set D.I) k}

/-- Use the actual integral model as the base for the test chart. -/
def testBase (hF : TestFixerStatement.{i,x,y,r,u,g}) (hS : TestSpecialStatement.{i,x,y,r,u,g})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (C : LocalLevi π ρ S) (hC : C.Integral) (a : TestPinning C) (e : (a.data P).Expansion w) :
    e.chart.Base 0 where
  model := C.B
  special := hS hp hr C hC a e
  points := hF hp hr C hC a e

omit [Finite k] in
theorem Transport.position_zero_iff : t.Position 0 ↔ ∀ τ a, t.shift τ a = 0 := by
  simp [Transport.Position]

open scoped Classical in
/-- Extension by zero of the constant function one on the zero grade. -/
theorem test_indicator (hL : TestLatticeStatement.{i,x,y,r,u,g})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (C : LocalLevi π ρ S) (hC : C.Integral) (a : TestPinning C) (e : (a.data P).Expansion w)
    (f : e.chart.Coordinates) (hd : (f.leading 0 0).range ≤ t.grade 0 0) :
    (fun x => if hx : x ∈ f.lattice 0 0 then
      (fun _ : t.grade 0 0 => (1 : ℂ)) (f.reduce 0 0 t hd ⟨x, hx⟩) else 0) =
    (RationalLie.lattice C.B).indicator (fun _ => (1 : ℂ)) := by
  have he := (hL hp hr C hC a e).1 f
  funext x
  have hx' : x ∈ f.lattice 0 0 ↔ x ∈ RationalLie.lattice C.B :=
    Set.ext_iff.mp he x
  by_cases hx : x ∈ f.lattice 0 0
  · rw [dite_eq_left hx]
    exact (Set.indicator_of_mem (hx'.mp hx) (fun _ => (1 : ℂ))).symm
  · rw [dite_eq_right hx]
    exact (Set.indicator_of_notMem (mt hx'.mpr hx) (fun _ => (1 : ℂ))).symm

end Langlands.Endoscopy.Weighted.Facet
