import Langlands.Stabilization.Descent.UnitaryFrame
import Langlands.Stabilization.Descent.UnitaryParameters

/-! # The positive Weyl cocycle at the rational unitary identity -/

noncomputable section
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Descent

open TwistedElliptic PrenormParameters

namespace UnitaryOrbit

/-- The permutation matrix interchanging the two middle coordinates. -/
def middle : Mat := !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]

open Classical in
/-- A scalar multiple of the indicated permutation, with the square of the
scalar prescribed by twisted conjugation. -/
def Chart.lift (C : Chart) (σ : Gal ℚ) (n : Geom C.L.group) : Prop :=
  ∃ b : K, b ^ 2 = (if outer C.a σ then -shift C.a σ else shift C.a σ) ∧
    C.m n = b • (if outer C.a σ then middle else 1)

open Classical in
/-- Read the rational point with the prescribed transporter and the explicit
representatives of its positive cocycle. -/
def Diagonal.realizes {C : Chart} (F : Diagonal C) (x : Geom C.L.group)
    (p : MW.Parameter F.A C.D) : Prop :=
  Readout (unitaryPoint C) x p ∧ p.val.mu = F.mu ∧
    ∀ σ : Gal ℚ,
      (∀ y, F.ab (p.val.ω σ y) = if outer C.a σ then (F.ab y).swap else F.ab y) ∧
      ∃ n, C.lift σ n ∧ F.A.T.Carries F.A.T n (p.val.ω σ) ∧
        F.A.Based n σ (C.q x) (C.D.z σ * C.q x) ∧
        n * (C.D.translatedCochain x σ)⁻¹ ∈ C.L.connectedPoints (C.q x)

end UnitaryOrbit

open UnitaryOrbit

/-- Identify the actual ordinary class and its unique positive representative
for the specified change of basis. -/
def UnitaryActionStatement : Prop :=
  UnitaryParametersStatement → ∀ (C : Chart) (F : Diagonal C) (x : Geom C.L.group),
    C.m x = g C.a →
      (∃! p, F.realizes x p) ∧
      ∀ p : MW.Parameter F.A C.D, Readout (unitaryPoint C) x p →
        F.realizes x p ∧ BasedAction p (C.q x) ∧
        chiOrd C.hG F.A C.D (MW.cls C.hG (unitaryPoint C)) =
          Quotient.mk (MW.conjugacy F.A C.D) p

end Langlands.Stabilization.Descent
