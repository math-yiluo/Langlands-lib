import Langlands.Stabilization.Geometric.Descent.MeasuredSlice
import Langlands.Stabilization.Geometric.UnipotentSystemSources

/-! # Rational slices in one simultaneous geometric coefficient system -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {d : RationalFibre q (A.semisimple e)}
    {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}

/-- The descendant coefficient problem used in a rational term. -/
def InvariantTerm.problem (Y : InvariantTerm.{u,v,w,r} A e) : CoefficientCase.{u,v,w,r} F :=
  ⟨Y.H, Y.Z, Y.character, S, Y.U, Y.D, Y.C⟩

/-- A slice at a bounded representative with its full coefficient family from
one specified simultaneous solution of the geometric recursion. -/
structure SystemSlice (X : P.Resolved) (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (p : RationalFibre.BoundedRep K d) where
  H : GlobalKGroup F
  l : H.Index
  E : GlobalDescendant q p.s H l
  data : InvariantSliceData.{u,v,w,r} hS p E
  mem : data.term.problem ∈ X.cases

namespace SystemSlice

variable {p : RationalFibre.BoundedRep K d} (Y : SystemSlice X hS p)

theorem elliptic : Y.data.C.EllipticInputs := X.elliptic Y.mem

variable (hint : ∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v)
    (R : ∀ d : RationalFibre q (A.semisimple e),
      fibreWeight q (A.semisimple e) (q.imageLevels K) (fun a => a.val.2.rep) d ≠ 0 →
        RationalFibre.BoundedRep K d)
    (W : ∀ d h, SystemSlice X hS (R d h))

/-- Geometric terms of the sum before any choice of representatives for the raw
orbital expansions. -/
def sum : InvariantSum.{u,v,w,r} A e K :=
  InvariantSum.ofBoundedReps hint R (fun d h => (W d h).data.term) (fun d h => (W d h).data.atRep)

theorem term_mem (d : RationalFibre q (A.semisimple e)) (h : (sum hint R W).weight d ≠ 0) :
    ((sum hint R W).term d h).problem ∈ X.cases := (W d h).mem

set_option maxHeartbeats 800000 in
/-- Equip exactly these terms with complete rows from their measured slices. -/
def completeRows (f : RawInvariant χ S) (hc : RationalComponentRatioStatement.{u})
    (hb : UnipotentBoundedStatement.{u}) (ho : UnipotentOutsideStatement.{u})
    (hR : RationalUnipotentRatioStatement.{u}) (hζ : χ.TrivialOnBoundedOutside S)
    (hu : UnipotentCentralProjectionStatement.{u,v,w,r,u}) (hcl : UnipotentClassStatement.{u})
    (hK : ∀ i, HyperspecialOutside S (K i))
    (M : ∀ d h, Nonempty ((W d h).data.MeasuredSlice f hc hb (hK (R d h).i))) :
    (sum hint R W).CompleteRows f := by
  let U := fun d h => (M d h).some.sliceRows (hint (R d h).i) ho hR hζ hu hcl (W d h).elliptic
  exact InvariantSliceRows.completeRows hint R U

end SystemSlice
end Langlands.Stabilization.Geometric.Descent
