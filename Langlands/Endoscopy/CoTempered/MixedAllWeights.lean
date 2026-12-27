import Langlands.Endoscopy.CoTempered.MixedAllField
import Langlands.Endoscopy.Classification.SwapQuadratic

/-! # Infinitesimal classes of the mixed comparison in common coordinates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MixedAllWeights
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u g r i o t v k n

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {H : StarPlace.{u,t} V}

/-- The Artin norm on the ground coordinates of the packet table. -/
def groundNorm [IsTopologicalGroup V] (H : StarPlace.{u,t} V) : WeilNorm V where
  norm := { toMonoidHom := (padicNorm H.F).norm.toMonoidHom.comp H.base.toMonoidHom
            continuous_toFun := (padicNorm H.F).norm.continuous.comp H.base.continuous }
  positive w := (padicNorm H.F).positive (H.base w)

/-- A common identification for the character twists and the infinitesimal
classes of every block, compatible with the specified dualities. -/
def Comparison (M : StarFieldModels H B) (R : InfinitesimalData.{t,v,k,n} B.C) : Prop :=
  MixedAllField.Realization M ∧
  ∃ e : R.Class ≃ IrreducibleBasis.{u,0} (weilSubgroup H.F H.E),
    (∀ b, (match H.lift with
      | none => dualBasisEquiv (e b)
      | some s => s.conjugateDual (e b)) = e (R.dual b)) ∧
    ∀ b, (R.classes b).map e = infinitesimalClasses (aClassOf (M.rep b))

/-- Transport the comparison to the place of the marked row. -/
theorem Comparison.atPlace {M : StarFieldModels H B} {R : InfinitesimalData.{t,v,k,n} B.C}
    (h : Comparison M R) {H' : StarPlace.{u,t} V} (e : H = H') :
    Comparison (e ▸ M : StarFieldModels H' B) R := by
  subst H'
  exact h

/-- The ordinary and quadratic catalog constructions of infinitesimal data
supply the class equivalences for the charted comparison. -/
def AllWeightsStatement : Prop :=
  (∀ {V : Type t} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    {B : PacketTable.{t,v,k,i,g,r,o} (W := V) none} {H : StarPlace.{u,t} V}
    (M : StarFieldModels H B) (O : B.OrdinaryCatalog),
    Key (W := V) none → H.lift = none → Comparison M (O.blocks (groundNorm H)).data) ∧
  (∀ {V : Type t} [Group V] [TopologicalSpace V] {q : Quadratic V}
    {B : PacketTable.{t,v,k,i,g,r,o} (some q)} {H : StarPlace.{u,t} V}
    (M : StarFieldModels H B) (s : QuadraticWeilLift H.F H.E) (R : ECR.WeilCatalog B.C s),
    H.lift = some s → (∀ b, R.realize b = aClassOf (M.rep b)) →
    Comparison M (.ofQuadratic R))

end Langlands.Endoscopy.CoTempered.MixedAllWeights
