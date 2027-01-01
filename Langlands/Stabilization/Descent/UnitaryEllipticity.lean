import Langlands.Stabilization.Descent.UnitaryAction
import Langlands.Stabilization.Descent.UnitaryRoots
import Langlands.Stabilization.Descent.ParameterChambers
import Langlands.Stabilization.Descent.ParameterEllipticity
import Langlands.Stabilization.Descent.ExceptionalParameters

/-! # The singular elliptic class of the rational unitary identity -/

noncomputable section
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Descent

open TwistedElliptic PrenormParameters StableParameters

namespace UnitaryOrbit

/-- Conorm of the fixed cocharacter with exponents `(i,j)` at `z`. -/
def powers (i j : ℤ) (z : Kˣ) : Kˣ × Kˣ := (z ^ (i + j), z ^ (i - j))

/-- Identify the abstract cocharacter space by its action on actual one-parameter
subgroups and by evaluating the restricted absolute roots. -/
def Diagonal.inFixedCoordinates {C : Chart} (F : Diagonal C) (M : Model F.A C.D)
    (L : Cocharacters M.coords) : Prop :=
  ∃ e : (ℚ × ℚ) ≃ₗ[ℚ] L.Y,
    (∀ σ y, L.gal σ y = y) ∧
    (∀ (w : F.A.T.weyl) (i j : ℤ), ∃ r s : ℤ,
      L.weyl w (e (i, j)) = e (r, s) ∧
      ∀ z, F.ab (w.val (F.ab.symm (powers i j z))) = powers r s z) ∧
    ∀ (a : F.A.T.OrbitRoot) (i j : ℤ), ∃ k : ℤ,
      L.root a (e (i, j)) = k ∧
      ∀ z : Kˣ, ∃ t : F.A.T.Points, C.m (F.A.T.incl t) = fixed (z ^ i, z ^ j) ∧
        GeometricRoot.value a.α t = z ^ k

end UnitaryOrbit

open UnitaryOrbit

/-- Realize the cocharacter criterion of VII.1.1 in the two fixed coordinates. -/
def UnitaryCocharactersStatement : Prop :=
  ∀ (C : Chart) (F : Diagonal C) (M : Model F.A C.D),
    ∃ L : Cocharacters M.coords, F.inFixedCoordinates M L

/-- The actual positive parameter has proper nontrivial connected Weyl group,
trivial chamber stabilizer and elliptic class outside the central locus. -/
def UnitaryEllipticityStatement : Prop :=
  ∀ (C : Chart) (F : Diagonal C) (x : Geom C.L.group) (p : MW.Parameter F.A C.D),
    C.m x = g C.a → F.realizes x p →
    ∀ (M : Model F.A C.D) (B : PrenormParameters.Comparison M) (U : ChamberComparison B),
      let q := B.pair p.val
      U.H.Normalized q ∧ U.H.fix q = {1} ∧
      (∃ a : F.A.T.OrbitRoot, a.active q.mu) ∧
      Nat.card (M.coords.central q.mu) = 4 ∧ M.coords.central q.mu ≠ ⊤ ∧
      q.classOf ∉ centralClasses M.coords ∧
      ∀ L : Cocharacters M.coords, F.inFixedCoordinates M L →
        L.ambient = {0} ∧ L.fixedCentre q = {0} ∧ L.Elliptic q.classOf

end Langlands.Stabilization.Descent
