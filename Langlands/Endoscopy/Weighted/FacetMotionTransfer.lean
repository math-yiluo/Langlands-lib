import Langlands.Endoscopy.Weighted.FacetOriginAverage
import Langlands.Endoscopy.Weighted.FacetMotionFibre

/-! # From geometric lifting and tame coordinates to rational motion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois LocalGalois.Separable Henniart.Laumon
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 160000

/-- The possible reductions at the origin of geometric points of a subsystem
transporting prescribed cocharacters are independent of the local field. -/
def MotionGeometricLiftStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {W : Words I} {h : R ⊆ R₀} {C : Chart R P} {C₀ : Chart R₀ P}
    {E : Chart R P'} {E₀ : Chart R₀ P'} {j : C.G ⟶ C₀.G} {j' : E.G ⟶ E₀.G},
    C.NormalizedBy W → E.NormalizedBy W → C₀.NormalizedBy W → E₀.NormalizedBy W →
    C₀.Restricts C h j → E₀.Restricts E h j' →
  ∀ {S : SplitChart R₀ k}, S.NormalizedBy W → S.Rational →
  ∀ (M : C₀.OriginModel S) (M' : E₀.OriginModel S)
    (z : GeometricLie.Points (AlgebraicClosure k) S.G)
    (L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop),
    M.reachesMotion C j z L → M'.reachesMotion E j' z L

/-- Tame parameters for a nonempty stable reduction fibre subject to an
embedding and conjugation of the invariant cocharacters. -/
def MotionTameParametersStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {W : Words I} {h : R ⊆ R₀} {C : Chart R P} {C₀ : Chart R₀ P} {j : C.G ⟶ C₀.G}
    {t : Transport R k} {t₀ : Transport R₀ k},
    t₀.Restricts t h → C.Realizes t → C₀.Realizes t₀ → C.NormalizedBy W → C₀.NormalizedBy W →
    C₀.Restricts C h j → C.MaxApartment → C₀.MaxApartment →
  ∀ {S : SplitChart R₀ k}, S.NormalizedBy W → S.Rational →
  ∀ (M : C₀.OriginModel S) {v w : ToralPoint D ℚ}, t₀.Position v → t₀.Position w →
  ∀ (hv : TamePoint (ringChar k) v) (hw : TamePoint (ringChar k) w), t₀.FixedDirection (w - v) →
  ∀ {a b : Lie.AffinePoints C₀.p.toSplitPinning.torus.toGrp (SeparableClosure F)},
    C₀.FullShift hv a → C₀.FullShift hw b →
  ∀ (z : GeometricLie.Points (AlgebraicClosure k) S.G)
    {L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop}, t.DirectionRelation L →
    (M.motionFibre C j a b z L).Nonempty →
    (∀ σ : Gal(SeparableClosure F/F), ∀ x ∈ M.motionFibre C j a b z L,
      σ • x ∈ M.motionFibre C j a b z L) →
    Nonempty (OriginFibre.TameParameters B (M.motionFibre C j a b z L))

namespace Chart.OriginModel

variable {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F']
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
  {W : Words I} {t : Transport R k} {t₀ : Transport R₀ k} {h : R ⊆ R₀}
  {C : Chart R P} {C₀ : Chart R₀ P} {E : Chart R P'} {E₀ : Chart R₀ P'}
  {j : C.G ⟶ C₀.G} {j' : E.G ⟶ E₀.G} {N : ℕ}
  {S : SplitChart R₀ k} (M : C₀.OriginModel S) (M' : E₀.OriginModel S)
  {v w : ToralPoint D ℚ} {a b : Lie.AffinePoints C₀.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
  {a' b' : Lie.AffinePoints E₀.p.toSplitPinning.torus.toGrp (SeparableClosure F')}
  {z : GeometricLie.Points (AlgebraicClosure k) S.G}
  {L : (D.X →ₗ[ℤ] ℤ) → (D.X →ₗ[ℤ] ℤ) → Prop}

/-- A rational point with specified reduction and direction pairs transfers
once geometric attainability, tame parameters and fixed points are available. -/
theorem exists_motion_partner (hgeom : MotionGeometricLiftStatement.{i,x,y,r,u,u'})
    (hpar : MotionTameParametersStatement.{i,x,y,r,u'})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hres : t₀.Restricts t h) (ht' : E.Realizes t) (ht₀ : C₀.Realizes t₀) (ht₀' : E₀.Realizes t₀)
    (hn : C.NormalizedBy W) (hn' : E.NormalizedBy W)
    (hn₀ : C₀.NormalizedBy W) (hn₀' : E₀.NormalizedBy W)
    (hj : C₀.Restricts C h j) (hj' : E₀.Restricts E h j')
    (hmax' : E.MaxApartment) (hmax₀' : E₀.MaxApartment)
    (hs : S.NormalizedBy W) (hsr : S.Rational) (hst : S.Realizes t₀ v)
    (hv₀ : t₀.Position v) (hw₀ : t₀.Position w)
    {hv : TamePoint (ringChar k) v} {hw : TamePoint (ringChar k) w} (hd : t₀.FixedDirection (w - v))
    (ha : C₀.FullShift hv a) (hb : C₀.FullShift hw b)
    (ha' : E₀.FullShift hv a') (hb' : E₀.FullShift hw b')
    (hL : t.DirectionRelation L) {m : rationalPoints C.G}
    (hm : M.ShiftedFibre a b z (geometricPoint C₀.G (rationalPoints.map j m)))
    (hl : ∀ l l', L l l' → C.TransportsPair (geometricPoint C.G m) l l') :
    ∃ m' : rationalPoints E.G,
      M'.ShiftedFibre a' b' z (geometricPoint E₀.G (rationalPoints.map j' m')) ∧
      ∀ l l', L l l' → E.TransportsPair (geometricPoint E.G m') l l' := by
  have hne : (M.motionFibre C j a b z L).Nonempty := by
    refine ⟨geometricPoint C.G m, ?_, hl⟩
    rwa [map_geometricPoint C C₀ j m] at hm
  have hne' : (M'.motionFibre E j' a' b' z L).Nonempty :=
    (M'.motionFibre_nonempty_iff hj').mpr (hgeom hp hr hn hn' hn₀ hn₀' hj hj' hs hsr M M' z L
      ((M.motionFibre_nonempty_iff hj).mp hne))
  have stable : ∀ σ : Gal(SeparableClosure F'/F'), ∀ x ∈ M'.motionFibre E j' a' b' z L,
      σ • x ∈ M'.motionFibre E j' a' b' z L :=
    M'.motionFibre_stable ht' hL fun σ _ hx =>
      M.shiftedFibre_galois M' hsr hst ht₀ ht₀' hv₀ ha hb hd ha' hb' hm σ hx
  obtain ⟨p⟩ := hpar hp hr hres ht' ht₀' hn' hn₀' hj' hmax' hmax₀' hs hsr M'
    hv₀ hw₀ hv hw hd ha' hb' z hL hne' stable
  obtain ⟨x, hx, hxfix⟩ := p.exists_fixed P' stable
  obtain ⟨m', rfl⟩ := OriginFibre.exists_geometric E.G x hxfix
  refine ⟨m', ?_, hx.2⟩
  rw [map_geometricPoint E E₀ j' m']
  exact hx.1

end Chart.OriginModel
end Langlands.Endoscopy.Weighted.Facet
