import Langlands.Endoscopy.Parameter.LocalGL
import Langlands.Weil.Archimedean
import Langlands.Weil.Local.Assembly
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Topology.Connected.Basic

/-! # Tempered parameters, component presentations and proper factorizations -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Parameter

universe u s

/-- A matrix model of the Weil form of an L-group. The projection to `W` is
the second coordinate, and the first coordinate is faithful on the dual group. -/
structure MatrixLGroup (W : Type u) [Group W] where
  n : ℕ
  group : Subgroup (ComplexGL n × W)
  connected : IsConnected ((fun g => (g, (1 : W))) ⁻¹' (group : Set (ComplexGL n × W)))

namespace MatrixLGroup
variable {W : Type u} [Group W] (L : MatrixLGroup W)

/-- The dual group in the matrix realization. -/
def dual : Subgroup (ComplexGL L.n) :=
  L.group.comap (MonoidHom.inl (ComplexGL L.n) W)

/-- Inclusion of the dual group in the L-group. -/
def includeDual (x : L.dual) : L.group := ⟨(x.val, 1), x.property⟩

end MatrixLGroup

/-- A tempered representative over the Weil projection. -/
structure TemperedParameter (k : LocalKind) (W : Type u) [Group W] [TopologicalSpace W] where
  L : MatrixLGroup W
  φ : LRep k W L.n
  tempered : TemperedL φ
  overWeil : ∀ a, (φ.val a, weilProj k W a) ∈ L.group

/-- Finite-place parameter on the local Weil group times the Deligne factor. -/
abbrev FiniteParameter (F : Type) [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :=
  TemperedParameter .nonarchimedean (Weil.Local.SepClosed.localWeilGroup F (AlgebraicClosure F))

/-- Real parameter on the nonsplit extension of the complex Weil group. -/
abbrev RealParameter := TemperedParameter .archimedean Weil.Archimedean.RealWeil

/-- Complex parameter on the multiplicative group of the complex numbers. -/
abbrev ComplexParameter := TemperedParameter .archimedean Weil.Archimedean.ComplexWeil

namespace TemperedParameter

variable {k : LocalKind} {W : Type u} [Group W] [TopologicalSpace W]
    (P : TemperedParameter k W)

/-- The homomorphism before forgetting the Weil coordinate. -/
def parameter : LSource k W →* P.L.group :=
  (P.φ.val.prod (weilProj k W)).codRestrict P.L.group P.overWeil

/-- Centralizer of the parameter inside the dual group. -/
def centralizer : Subgroup (ComplexGL P.L.n) :=
  P.L.dual ⊓ Subgroup.centralizer (Set.range P.φ.val)

/-- Presentation of the finite component group. The kernel consists of
elements in the identity component times central elements fixed by Weil. -/
structure Components (S : Type s) [Group S] where
  proj : P.centralizer →* S
  onto : Function.Surjective proj
  kernel : ∀ x, proj x = 1 ↔ ∃ y : P.centralizer, y ∈ connectedComponent 1 ∧
    (x.val * y.val⁻¹) ∈ Subgroup.centralizer (P.L.dual : Set (ComplexGL P.L.n))

/-- The connected centralizer defining the dual endoscopic group. -/
def endoscopicDual (x : P.centralizer) : Set (ComplexGL P.L.n) :=
  connectedComponentIn {g | g ∈ P.L.dual ∧ g * x.val = x.val * g} 1

/-- Properness refers to the connected centralizer in the dual group. -/
def Proper (x : P.centralizer) : Prop :=
  P.endoscopicDual x ≠ (P.L.dual : Set (ComplexGL P.L.n))

/-- A factorization through an endoscopic L-group, with the embedding over
Weil and the equality of parameters on the entire Langlands group. -/
structure Factorization (x : P.centralizer) where
  semisimple : Module.End.IsSemisimple (Matrix.toLin' x.val.val)
  lower : TemperedParameter k W
  ξ : lower.L.group →* P.L.group
  injective : Function.Injective ξ
  continuous : Continuous ξ
  overWeil : ∀ g, (ξ g).val.2 = g.val.2
  image : Set.range (fun g : lower.L.dual => (ξ (lower.L.includeDual g)).val.1) =
    P.endoscopicDual x
  factors : ξ.comp lower.parameter = P.parameter

end TemperedParameter
end Langlands.Endoscopy.Generic
