import Langlands.Stabilization.Geometric.CoefficientFamilies

/-! Cases for induction on geometric coefficients. -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- A coefficient problem at one finite set of places of a fixed number field. -/
structure CoefficientCase (F : Type u) [Field F] [NumberField F] where
  G : GlobalKGroup F
  Z : GlobalCentralTorus G
  ζ : Z.Character
  V : Finset (Place F)
  T : GeometricTests ζ V
  D : DistributionBasis ζ V T
  C : CoefficientFamilies.{u,v,w,r} D

namespace CoefficientCase

variable {F : Type u} [Field F] [NumberField F]
    (A : CoefficientCase.{u,v,w,r} F)

/-- The same place set on the chosen auxiliary extension. -/
def auxiliary (e : A.C.proper.reps.Index)
    (B : CoefficientFamilies.{u,v,w,r} (A.C.proper.aux e).basis) :
    CoefficientCase.{u,v,w,r} F :=
  let E := A.C.proper.aux e
  ⟨E.H, E.center, E.character, A.V, E.tests, E.basis, B⟩

/-- Compatibility of the two inductive inputs with the smaller coefficient family. -/
def Uses (e : A.C.proper.reps.Index)
    (B : CoefficientFamilies.{u,v,w,r} (A.C.proper.aux e).basis) : Prop :=
  let E := A.C.proper.aux e
  ∀ d : ↥E.basis.Δ,
    (⟨e, d⟩ ∈ A.C.lowerEll ↔ d.val ∈ B.Δell) ∧
    A.C.lower .orbital ⟨e, d⟩ = B.stable .orbital E.quasiSplit d ∧
    A.C.lower .elliptic ⟨e, d⟩ =
      if E.basis.admissibleΔE d.val then B.stable .elliptic E.quasiSplit d else 0

/-- Closure under the particular proper inputs of the coefficient recursion. -/
def ClosedUnderAuxiliaries (S : Set (CoefficientCase.{u,v,w,r} F)) : Prop :=
  ∀ A ∈ S, ∀ e : A.C.proper.reps.Index, ∃ B, A.auxiliary e B ∈ S ∧ A.Uses e B

/-- Smaller cases in the prescribed range, including the quasi-split step at equal dimension. -/
def smallerCases (S : Set (CoefficientCase.{u,v,w,r} F)) :
    Set (CoefficientCase.{u,v,w,r} F) :=
  {B ∈ S | B.G.Smaller A.G}

end CoefficientCase

end Langlands.Stabilization.Geometric
