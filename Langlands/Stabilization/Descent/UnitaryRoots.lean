import Langlands.Stabilization.Descent.UnitaryFrame
import Langlands.Stabilization.TwistedElliptic.CentralWeylReduction

/-! # The signed root test at the unitary identity -/

noncomputable section
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Descent

open TwistedElliptic

namespace UnitaryOrbit

/-- Coordinates on the fixed diagonal torus. -/
def fixed (v : Kˣ × Kˣ) : Mat :=
  Matrix.diagonal ![(v.1 : K), (v.2 : K), ↑v.2⁻¹, ↑v.1⁻¹]

abbrev FunctionOnTorus := Kˣ × Kˣ → Kˣ

def ratio : FunctionOnTorus := fun v => v.1 / v.2
def product : FunctionOnTorus := fun v => v.1 * v.2

namespace Diagonal

variable {C : Chart} (F : Diagonal C)

/-- Absolute root with the indicated matrix indices. -/
def entry (a : F.A.T.OrbitRoot) (i j : Fin 4) : Prop :=
  ∀ s : F.A.T.Points, let X := C.m (F.A.T.incl s)
    (GeometricRoot.value a.α s : K) = X i i / X j j

/-- Upper triangular positive roots. -/
def positive (a : F.A.T.OrbitRoot) : Prop := ∃ i j, i < j ∧ F.entry a i j

/-- Orbit norm in the two product coordinates. -/
def orbitNorm (a : F.A.T.OrbitRoot) : FunctionOnTorus :=
  fun z => GeometricRoot.value a.normRoot (F.ab.symm z)

/-- Restrict the absolute root to the fixed torus. -/
def restricts (a : F.A.T.OrbitRoot) (f : FunctionOnTorus) : Prop :=
  ∀ v, ∃ s : F.A.T.Points, C.m (F.A.T.incl s) = fixed v ∧ GeometricRoot.value a.α s = f v

/-- Keep norms and restrictions together before imposing the signed test. -/
def positiveTable : Set (FunctionOnTorus × FunctionOnTorus) :=
  {p | ∃ a, F.positive a ∧ F.orbitNorm a = p.1 ∧ F.restricts a p.2}

/-- The distinct restrictions selected by the signed test. -/
def selected (pos : Prop) : Set FunctionOnTorus :=
  {f | ∃ a : F.A.T.OrbitRoot, (pos → F.positive a) ∧ a.active F.mu ∧ F.restricts a f}

end Diagonal
end UnitaryOrbit

open UnitaryOrbit

open Classical in
/-- The positive system at the rational identity consists of the two
simple roots of type D₂. The outer action exchanges them. -/
def UnitaryRootsStatement : Prop :=
  ∀ (C : Chart) (F : Diagonal C),
    (∀ i j : Fin 4, (∃ a, F.entry a i j) ↔ i ≠ j) ∧
    (∀ a : F.A.T.OrbitRoot, (∃ i j, i ≠ j ∧ F.entry a i j) ∧
      ¬ a.toRoot.Long ∧ ¬ a.toRoot.Short) ∧
    (∀ v, ∃ s : F.A.T.Points, C.m (F.A.T.incl s) = fixed v ∧ F.A.T.twist s = s ∧
      F.ab (F.A.T.conorm s) = (product v, ratio v)) ∧
    F.positiveTable = {((fun z => z.2 ^ 2), ratio), ((fun z => z.1 ^ 2), product),
      (product, fun v => v.1 ^ 2), (ratio, fun v => v.2 ^ 2)} ∧
    F.selected True = {ratio, product} ∧ F.selected False = {ratio, product, ratio⁻¹, product⁻¹} ∧
    ∀ (σ : Gal ℚ) (n : Geom C.L.group) (w : MulAut F.A.T.Target), F.A.T.Carries F.A.T n w →
      (∀ y, F.ab (w y) = if outer C.a σ then (F.ab y).swap else F.ab y) →
      ∀ v y, C.m y = fixed v →
        C.m (n * (σ • y) * n⁻¹) = fixed (onUnit σ v.1,
          if outer C.a σ then (onUnit σ v.2)⁻¹ else onUnit σ v.2)

end Langlands.Stabilization.Descent
