import Langlands.Endoscopy.Data.Out
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Central groups and indices of an endoscopic datum -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

universe u

/-- Number of connected components in the given group topology, with value zero if infinite. -/
def componentOrder (A : Type*) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] : ℕ :=
  (Subgroup.connectedComponentOfOne A).index

/-- Identity component of a subgroup, viewed inside the same ambient group. -/
def neutral {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (U : Subgroup A) : Subgroup A :=
  (Subgroup.connectedComponentOfOne U).map U.subtype

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n}

/-- Fixed dual centre, by centralizing all lifts as well as the dual group. -/
def fixedG (L : TwistedMatrixLGroup W) : Subgroup (ComplexGL L.n) :=
  L.dual ⊓ (Subgroup.centralizer (L.group : Set _)).comap (MonoidHom.inl _ W)

/-- The twist-fixed points of the connected fixed centre. -/
def kappaG (L : TwistedMatrixLGroup W) : Subgroup (ComplexGL L.n) :=
  neutral (fixedG L) ⊓ Subgroup.centralizer {L.twist}

variable (D : EndoscopicDatum L a)

/-- The endoscopic dual centre. -/
def centreH : Subgroup (ComplexGL L.n) :=
  D.dual ⊓ Subgroup.centralizer (D.dual : Set _)

/-- The fixed endoscopic dual centre. -/
def fixedH : Subgroup (ComplexGL L.n) :=
  D.dual ⊓ (Subgroup.centralizer (D.group : Set _)).comap (MonoidHom.inl _ W)

/-- Intersection of the endoscopic centre with the connected fixed ambient centre. -/
def overlap : Subgroup (ComplexGL L.n) := neutral (fixedG L) ⊓ centreH D

/-- The order of the barred group in Arthur (3.2.2). -/
def barredCentreOrder : ℕ := (fixedG L).relIndex (fixedH D)

/-- The index of the product of the fixed ambient centre and the endoscopic dual group. -/
def barredAutOrder : ℕ := (D.dual ⊔ fixedG L).relIndex D.aut

/-- The ambient central elements normalizing the endoscopic datum. -/
def centralLifts : Subgroup (ComplexGL L.n) := center L.toMatrixLGroup ⊓ D.aut

/-- The homomorphism from the central lifts to automorphisms modulo the endoscopic dual. -/
def centralMap : centralLifts D →* D.AutModDual :=
  (QuotientGroup.mk' (D.dual.subgroupOf D.aut)).comp
    (Subgroup.inclusion (show centralLifts D ≤ D.aut from inf_le_right))

/-- Central lifts modulo the intersection with the endoscopic dual, with quotient topology. -/
abbrev centralQuotient := centralLifts D ⧸ (centralMap D).ker

/-- Index measuring the obstruction to lifting a fixed central coset by a fixed element. -/
def centralDefect : ℕ := (D.dual ⊔ fixedG L).relIndex D.outKernel

/-- Mœglin–Waldspurger's three central component factors. -/
def delta : ℚ :=
  (componentOrder (fixedG L) : ℚ) * (componentOrder (fixedH D) : ℚ)⁻¹ * componentOrder (overlap D)

end Langlands.Stabilization.Coefficient
