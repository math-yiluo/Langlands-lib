import Langlands.Geometry.EtaleFrobeniusFixedPointDescent
import Langlands.Shimura.PEL.HarrisKottwitzClosedPointLift

/-! # Specializing from an integral lift of a Frobenius fixed point -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisKottwitz

open _root_.AlgebraicGeometry _root_.CategoryTheory IsLocalRing NumberField
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

universe u

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)

local notation "O" => v.valuationSubringAtPrime F
local notation "A" => Langlands.Cohomology.EtaleSmoothProperInertia.localClosureIntegers v
local notation "k" => ResidueField O
local notation "κ" => LocalResidueClosure v
local notation "Spec[" T "]" => Spec (CommRingCat.of T)
local notation "sp[" φ "]" => Spec.map (CommRingCat.ofHom φ)

set_option maxHeartbeats 1500000 in
/-- A geometric point fixed by a lift of the `j`-th Frobenius power specializes
from an integral point of the smooth model fixed by the geometric local
Frobenius to the power `j`. -/
def equivariantFixedPointLift {X X₀ Xs : Scheme.{u}}
    (f : X ⟶ Spec[O]) [Smooth f] (f₀ : X₀ ⟶ Spec[k]) (c : X₀ ⟶ X)
    (hc : c ≫ f = f₀ ≫ sp[residue O])
    (pr : Xs ⟶ X₀) (s : Xs ⟶ Spec[κ])
    (hpr : pr ≫ f₀ = s ≫ sp[localGeometricResidueMap v])
    {j : ℕ} (hj : j ≠ 0) {Fj : Xs ⟶ Xs}
    (hFj : Fj ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
    (y : fixedPoints s (𝟙 Xs) (𝟙 Xs) Fj) :
    {a : Spec[A] ⟶ X //
      a ≫ f = sp[valuationSubringToLocalClosureIntegers v] ∧
      Scheme.closedGeometricPoint A ≫ a = (y.1 ≫ pr) ≫ c ∧
      localIntegerSpectrumMap v (geometricFrobeniusLift v ^ j) ≫ a = a} := by
  apply Classical.choice
  let := placeClosedResidueAlgebra v
  let : IsAlgClosure k κ := placeClosedResidue_isAlgClosure v
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  let E := FiniteField.galoisExtension k j
  let e : E →ₐ[k] κ := IsAlgClosed.lift
  obtain ⟨x, hx, hxy⟩ := frobeniusFixedPointDescent f₀ pr s hpr hj hFj y e
  have hxc : (x ≫ c) ≫ f = sp[(algebraMap k E).comp (residue O)] := by
    rw [Category.assoc, hc, ← Category.assoc, hx]
    change sp[algebraMap k E] ≫ sp[residue O] = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨a, ha, hay, hfixed⟩ :=
    exists_equivariant_localPointLift v f hj e (x ≫ c) hxc
  exact ⟨⟨a, ha, by rw [hay, ← Category.assoc, hxy], hfixed⟩⟩

end Langlands.Shimura.PEL.HarrisKottwitz
