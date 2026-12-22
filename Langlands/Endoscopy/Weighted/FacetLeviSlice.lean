import Langlands.Endoscopy.Weighted.FacetFaceAverage
import Langlands.Endoscopy.Weighted.FacetCellExpansion
import Langlands.Endoscopy.Weighted.FacetSubsystem
import Langlands.Endoscopy.Weighted.FacetModel
import Langlands.Endoscopy.Weighted.FacetCoordinatesProof
import Langlands.Endoscopy.Weighted.FacetFixedGradeProof
import Langlands.Endoscopy.Weighted.FacetLiftGradeProof
import Langlands.Endoscopy.Weighted.FacetFiniteGradeProof
import Langlands.Endoscopy.Weighted.RegularParameterProof

/-! # Parabolics and finite tests in an intermediate Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

/-- Enumerate all parabolics of the intermediate Levi with the original Levi
factor, using the compact induced by intersection at the special point. -/
def LeviParabolicsStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ →
    ∀ {Y : Inherited t S W v₀ e P} (J : Y.Parabolic T q),
      Nonempty (LocalParabolics J.model J.j)

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {s : Transport T k} {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {J : Y.Parabolic T q}
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'} {J' : Y'.Parabolic T q}

omit [Finite k] in
theorem Transport.Restricts.invariant {h : T ⊆ R} (hs : t.Restricts s h)
    (he : t.Invariant e) : s.Invariant e where
  weyl a ha := he.weyl a (leviWeyl_mono h ha)
  descent τ z := by rw [hs.weight]; exact he.descent τ z

omit [Finite k] in
theorem Transport.Restricts.admissible {h : T ⊆ R} (hs : t.Restricts s h)
    (hv : t.Admissible v d) : s.Admissible v d :=
  ⟨hs.position hv.1, hv.2⟩

namespace Inherited.Parabolic

section Slices
variable [FiniteDimensional ℝ V]

theorem exists_slice (hP : LeviParabolicsStatement.{i,x,y,r,u,w})
    (hB : LeviBaseStatement.{i,x,y,r,u}) (hT : SubsystemTransportStatement.{i,x,y,r,u})
    (hL : SubsystemLatticeStatement.{i,x,y,r,u})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) (hv : t.Position v)
    (J : Y.Parabolic T q) (d : ℚ) :
    ∃ s : Transport T k, Nonempty (J.Slice s v d) := by
  obtain ⟨s, hs, hreal⟩ := hT Y.realizes J.restricts
  obtain ⟨⟨b⟩, hb⟩ := descent_of_pieces coordinatesStatement fixedGrade
    liftGradeStatement finiteGrade hreal
  obtain ⟨p⟩ := hP hp hr he h₀ J
  exact ⟨s, ⟨Slice.ofLeviBase hB hp hr h₀ hs hreal b (hL J.restricts Y.f b)
    (hb b v d (hs.position hv)).2 p⟩⟩

/-- The same transported Levi grade can be used over both fields. -/
theorem exists_paired_slices
    (hP : LeviParabolicsStatement.{i,x,y,r,u,w}) (hP' : LeviParabolicsStatement.{i,x,y,r,u',w})
    (hB : LeviBaseStatement.{i,x,y,r,u}) (hB' : LeviBaseStatement.{i,x,y,r,u'})
    (hT : SubsystemTransportStatement.{i,x,y,r,u}) (hT' : SubsystemTransportStatement.{i,x,y,r,u'})
    (hL : SubsystemLatticeStatement.{i,x,y,r,u}) (hL' : SubsystemLatticeStatement.{i,x,y,r,u'})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) (hv : t.Position v)
    (J : Y.Parabolic T q) (J' : Y'.Parabolic T q) (d : ℚ) :
    ∃ s : Transport T k, Nonempty (J.Slice s v d) ∧ Nonempty (J'.Slice s v d) := by
  obtain ⟨s, ⟨L⟩⟩ := exists_slice hP hB hT hL hp hr he h₀ hv J d
  obtain ⟨s', ⟨L'⟩⟩ := exists_slice hP' hB' hT' hL' hp hr he h₀ hv J' d
  have hh := L.restriction.unique L'.restriction
  subst s'
  exact ⟨s, ⟨L⟩, ⟨L'⟩⟩

end Slices

namespace Slice

variable (L : J.Slice s v d) (L' : J'.Slice s v d)

/-- The common full fixer reductions used when descending inside the Levi. -/
theorem exists_paired_at (hM : CommonModelStatement.{i,x,y,r,u,u'})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hv : t.Position v) :
    ∃ Z : Residual s v, Nonempty (L.inherited.At Z) ∧ Nonempty (L'.inherited.At Z) := by
  obtain ⟨M⟩ := hM hp hr L.inherited.words L'.inherited.words L.realizes L'.realizes
    (L.restriction.position hv) L.b L'.b
  exact ⟨M.M, ⟨⟨M.left, M.full⟩⟩, ⟨⟨M.right, M.full'⟩⟩⟩

variable {Z : Residual t v} {Z₁ : Residual s v} (U : Y.At Z) (U₁ : L.inherited.At Z₁)

def inclusion (h : ∀ x, J.L.Fixes v x → Y.C.Fixes v (rationalPoints.map J.l x)) :
    U₁.Inclusion U where
  sub := J.sub
  transport := L.restriction
  j := J.l
  restricts := J.restricts
  mem x hx := (U.full _).mpr (h x ((U₁.full _).mp hx))

/-- After translation, the cell's Levi mass is the volume of the full
fixer of the new position inside the Levi. -/
theorem leviMass_eq_volume {v' : ToralPoint D ℚ} {Z' : Residual t v'}
    (U' : Y.At Z') {n : rationalPoints Y.C.G}
    (hn : ∀ g, g ∈ U.compact.K ↔ n⁻¹ * g * n ∈ U'.compact.K)
    (h : ∀ x, J.L.Fixes v x ↔ Y.C.Fixes v (rationalPoints.map J.l x)) :
    J.leviMass U' n = U₁.volume := by
  have he : {x | n⁻¹ * rationalPoints.map J.l x * n ∈ U'.compact.K} =
      (U₁.compact.K : Set (rationalPoints L.inherited.C.G)) := by
    ext x
    exact (hn _).symm.trans ((U.full _).trans ((h x).symm.trans (U₁.full x).symm))
  unfold leviMass
  rw [he]
  rfl

end Slice
end Inherited.Parabolic

end Langlands.Endoscopy.Weighted.Facet
