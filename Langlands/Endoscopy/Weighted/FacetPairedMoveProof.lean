import Langlands.Endoscopy.Weighted.FacetPairedMoveReduction
import Langlands.Endoscopy.Weighted.FacetOriginAverage
import Langlands.Endoscopy.Weighted.FacetOriginParametersProof

/-! # Partner moves at tame positions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme OriginFibre
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- A stable translate over the tame field contains a Galois-fixed point. -/
theorem OriginFibre.translatedFibre_fixed {D : BasedDatum.{i,x,y}} {R : Set D.I}
    {k : Type r} [Field k] [Finite k] {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {A : FieldFrame k L} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k} {v : ToralPoint D ℚ} {S : SplitChart R k} {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (hv : t.Position v) (M : C.OriginModel S)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure L)} (hh : C.Shift v h)
    (a : GeometricLie.Points (SeparableClosure L) C.G)
    (ha : ∀ σ ∈ B.tameField.fixingSubgroup, σ • a = a)
    (z : GeometricLie.Points (AlgebraicClosure k) S.G)
    (hst : ∀ σ : Gal(SeparableClosure L/L), ∀ y ∈ translatedFibre M h a z,
      σ • y ∈ translatedFibre M h a z) :
    ∃ y ∈ translatedFibre M h a z, ∀ σ : Gal(SeparableClosure L/L), σ • y = y := by
  obtain ⟨p⟩ := tameParameters_left hp hr ht hv M hh a ha z hst
  exact p.exists_fixed P hst

/-- The same pair of rational moves works at every tame depth. -/
theorem facetPairedMove : FacetPairedMoveStatement.{i,x,y,r,u,u'} :=
  pairedMove_of_translated_fixed (fun hp => translatedFibre_fixed hp)

end Langlands.Endoscopy.Weighted.Facet
