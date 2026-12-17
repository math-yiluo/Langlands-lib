import Langlands.Endoscopy.Principal.TorusComplex
import Langlands.Weil.Local.Assembly
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

open Principal

universe u v

/-- The four cases of the χ-data argument for an indivisible restricted root.
The last case contributes χ(1) = 1. -/
def rootArgument {K : Type u} [Field K] (typeTwo : Bool) (s : ℂˣ) (z a : Kˣ) : K :=
  if s = 1 then 1
  else if typeTwo then
    if s = -1 then (z : K) + 1 else ((z : K) ^ 2 - 1) / (a : K)
  else ((z : K) - 1) / (a : K)

/-- Numerical data on one orbit of indivisible restricted roots. -/
structure RootTerm (F : Type u) [Field F] where
  K : Type u
  [field : Field K]
  [algebra : Algebra F K]
  [finite : FiniteDimensional F K]
  typeTwo : Bool
  dualNorm : ℂˣ
  norm : Kˣ
  a : Kˣ
  χ : Kˣ →* ℂˣ
  nonzero : rootArgument typeTwo dualNorm norm a ≠ 0

attribute [instance] RootTerm.field RootTerm.algebra RootTerm.finite

variable {F : Type u} [Field F]

def RootTerm.value (r : RootTerm F) : ℂˣ := r.χ (Units.mk0 _ r.nonzero)

/-- One root term for each Galois orbit in the product. -/
structure RootProduct (F : Type u) [Field F] where
  Orbit : Type u
  [finite : Fintype Orbit]
  term : Orbit → RootTerm F

attribute [instance] RootProduct.finite

def RootProduct.deltaII (r : RootProduct F) : ℂˣ := ∏ i, (r.term i).value

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Underlying groups on the two sides of the pairing. -/
abbrev GaloisSide (F : Type u) [Field F] := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F
abbrev WeilSide (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] := Weil.Local.SepClosed.localWeilGroup F (AlgebraicClosure F)

/-- Inputs to the joint ΔI and ΔIII term for two matching pairs. -/
structure PairingTerm (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  U : Type u
  S : Type u
  Sdual : Type u
  Udual : Type u
  [groupU : CommGroup U]
  [groupS : CommGroup S]
  [groupSdual : CommGroup Sdual]
  [groupUdual : CommGroup Udual]
  X : TorusComplex (GaloisSide F) U S
  Y : TorusComplex (WeilSide F) Sdual Udual
  pairing : TorusComplex.Pairing X Y
  geometric : (GaloisSide F → U) × S
  dual : (WeilSide F → Sdual) × Udual
  geometric_cycle : X.IsCycle geometric
  dual_cycle : Y.IsCycle dual

attribute [instance] PairingTerm.groupU PairingTerm.groupS
  PairingTerm.groupSdual PairingTerm.groupUdual

/-- The inverse pairing in the geometric convention. -/
def PairingTerm.deltaImp (p : PairingTerm F) : ℂˣ := (p.pairing.pair p.geometric p.dual)⁻¹

/-- Inputs indexed by the matching locus, with pair-dependent complexes. -/
structure Bifactor (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (D : Type v) where
  roots : D → RootProduct F
  cycles : D → D → PairingTerm F

namespace Bifactor
variable {D : Type v} (b : Bifactor F D)

/-- Relative factor with ΔIV omitted. -/
def relative (x y : D) : ℂˣ :=
  (b.roots x).deltaII * (b.roots y).deltaII⁻¹ * (b.cycles x y).deltaImp

def IsFactor (Δ : D → ℂˣ) : Prop := ∀ x y, Δ x * (Δ y)⁻¹ = b.relative x y

/-- The ratio condition on the cohomological contribution. -/
def Transitive : Prop := ∀ x y z,
  (b.cycles x y).deltaImp * (b.cycles y z).deltaImp = (b.cycles x z).deltaImp

end Bifactor

/-- Criterion for a unique transfer factor at a prescribed nonzero base value. -/
def BifactorNormalizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : Type v} (b : Bifactor F D) (x : D) (c : ℂˣ),
    b.Transitive ↔ ∃! Δ : D → ℂˣ, b.IsFactor Δ ∧ Δ x = c

end Langlands.Endoscopy.SimultaneousTransfer
