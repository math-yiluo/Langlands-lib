import Langlands.Stabilization.Local.AdelicCuts
import Langlands.Stabilization.Local.AlmostCompact
import Langlands.Stabilization.Global.PlaceTests

/-! # One almost compact factor over a finite place -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Stabilization.Global.HeckeData

namespace Langlands.Stabilization.Local.PlacePieces

open Spectral LeviPeak HeightChart

/-- The local component at a finite place is allowed to have noncompact
support in its height direction. Its heights must map properly into the
adelic height space. -/
def Statement : Prop :=
  AlmostCompactStatement.{0,0} → AdelicCuts.Statement → HeightFibre.Statement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} (P : AdelicDiscreteModel D) (p : FinitePlace F)
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    (e : H ≃ₜ* PlaceGroupPoints F G (.inr p)) {Y : Type} [AddCommGroup Y]
    (C : HeightChart H Y) (σ : Y → P.A),
    (∀ z, P.B.height (ofPlace F G (.inr p) (e z)) = σ (C.height z)) →
    (∀ T : Set P.A, IsCompact T → (σ ⁻¹' T).Finite) →
    ∀ (g : C.ac) (v : D.Test),
    let prod := fun a : H → ℂ => multiplyAt (.inr p) (fun t => a (e.symm t)) (fun r => v.val r.val)
    let s := fun y => {X | X - σ y ∈ P.B.height '' tsupport v.val}
    let units := fun f : D.Test => ∀ (K : AdelicLevels F G) (V : Finset (FinitePlace F)),
      p ∈ V → IsUnitOff K.L V v.val → IsUnitOff K.L V f.val
    LocallyFinite s ∧ (∀ y, IsCompact (s y)) ∧
    (∃ R : ℝ, ∀ y, volume (s y) ≤ ENNReal.ofReal R) ∧
    ∃ (w : Y → D.Test) (U : OpenSubgroup (FiniteAdelicGroupPoints F G)),
      IsCompact (U : Set (FiniteAdelicGroupPoints F G)) ∧
      (∀ y, (w y).val = prod (C.slice y g).val ∧ units (w y)) ∧
      (∀ y, ∀ k ∈ finiteLevel U, ∀ a, (w y).val (k * a) = (w y).val a) ∧
      (∀ y a, P.B.height a ∉ s y → (w y).val a = 0) ∧
      (∀ a, prod g.val a = ∑' y, (w y).val a) ∧
      ∃ h : Cut P, h.h = prod g.val ∧ ∀ X, ContDiff ℝ ∞ (h.b X) ∧ units (h.test X)

end Langlands.Stabilization.Local.PlacePieces
