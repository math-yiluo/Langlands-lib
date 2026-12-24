import Langlands.Stabilization.Geometric.Descent.SystemSlice
import Langlands.Stabilization.Geometric.Descent.SplitEllipticity

/-! # Support of the rational descent terms on the full ordinary basis -/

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
    {C : CoefficientFamilies.{u,v,w,r} A} {K : ∀ i, Levels (G.component i).G}
    {P : CoefficientSystem.{u,v,w,r} F} {X : P.Resolved}
    {hc : RationalComponentRatioStatement.{u}} {hb : UnipotentBoundedStatement.{u}}

namespace InvariantTerm.Rows

variable {U : InvariantTerm.{u,v,w,r} A e} (W : U.Rows K)

include W in
/-- A nonzero descendant coefficient on this orbit forces an elliptic
orbital label upstairs when the lift is elliptic. -/
theorem mem_Γell (hs : IsElliptic (G.component U.i).reductive U.s)
    (b : ↥(U.D.ΓunipAt (U.H.indices S U.l))) (hb : b ∈ U.d.invariantOrbit U.D U.coordinate)
    (hne : U.C.aEll b.val ≠ 0) : e ∈ A.Γell := by
  obtain ⟨j, rfl⟩ := LocalDescendant.exists_row_of_aEll_ne_zero W.N W.projection b hne
  have h := (W.descent j).1.mpr hb
  let E := fun a : Σ i, Σ s, RationalPair G i s => (G.component a.1).Elliptic a.2.1
  have ht : E (W.row j).key := by
    rw [(W.raw j).fixed]
    exact (elliptic_iff_isElliptic _ _ U.semisimple).mpr hs
  exact h ▸ (W.row j).rep.mem_Γell A ht

include W in
theorem value_zero (hs : IsElliptic (G.component U.i).reductive U.s)
    (he : e ∉ A.Γell) : U.value = 0 := by
  unfold value LocalDescendant.normalizedRationalOrbit LocalDescendant.invariantOrbitSum
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b hb => ?_)
  exact by_contra fun h => he (W.mem_Γell hs b (Set.Finite.mem_toFinset _ |>.mp hb) h)

end InvariantTerm.Rows

/-- Measured slices at all contributing rational classes of a basis label.
The ambient raw projection is required only on the ordinary elliptic subset. -/
structure MeasuredSystem (X : P.Resolved) (C : CoefficientFamilies.{u,v,w,r} A) (e : A.Γ)
    (hc : RationalComponentRatioStatement.{u}) (hb : UnipotentBoundedStatement.{u}) where
  ambient : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases
  hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S
  unramified : χ.TrivialOnBoundedOutside S
  K : ∀ i, Levels (G.component i).G
  hK : ∀ i, HyperspecialOutside S (K i)
  integral : ∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v
  f : RawInvariant χ S
  projection : e ∈ A.Γell → f.Projection C e K
  rep : ∀ d : RationalFibre q (A.semisimple e),
    fibreWeight q (A.semisimple e) (q.imageLevels K) (fun a => a.val.2.rep) d ≠ 0 →
      RationalFibre.BoundedRep K d
  slice : ∀ d h, SystemSlice X hS (rep d h)
  measured : ∀ d h, Nonempty ((slice d h).data.MeasuredSlice f hc hb (hK (rep d h).i))

namespace MeasuredSystem

variable (Y : MeasuredSystem X C e hc hb)
    (ho : UnipotentOutsideStatement.{u}) (hR : RationalUnipotentRatioStatement.{u})
    (hu : UnipotentCentralProjectionStatement.{u,v,w,r,u}) (hcl : UnipotentClassStatement.{u})

def sum : InvariantSum.{u,v,w,r} A e Y.K := SystemSlice.sum Y.integral Y.rep Y.slice

def rows : Y.sum.CompleteRows Y.f :=
  SystemSlice.completeRows Y.integral Y.rep Y.slice Y.f hc hb ho hR Y.unramified hu hcl Y.hK Y.measured

include ho hR hu hcl in
theorem inner_zero (he : e ∉ A.Γell) (d : RationalFibre q (A.semisimple e)) : Y.sum.inner d = 0 := by
  by_cases h : Y.sum.weight d ≠ 0
  · rw [Y.sum.inner_eq d h]
    exact ((Y.rows ho hR hu hcl).rows d h).value_zero (Y.rep d h).elliptic he
  exact dite_eq_right h

include ho hR hu hcl in
/-- Extend invariant descent to every admissible ordinary basis label. -/
theorem descent (hd : InvariantDescentStatement.{u,v,w,r}) (hadm : A.admissibleΓ e) :
    (Function.support fun d => Y.sum.weight d * Y.sum.inner d).Finite ∧ C.aEll e = Y.sum.value := by
  by_cases he : e ∈ A.Γell
  · exact (Y.rows ho hR hu hcl).descent hc Y.hK hd (Y.projection he) Y.hS he hadm
  have hz : C.aEll e = 0 := by
    by_contra h
    exact he (((X.elliptic Y.ambient).1 e h).1)
  simp [InvariantSum.value, rationalDescentSum, Y.inner_zero ho hR hu hcl he, hz]

end MeasuredSystem
end Langlands.Stabilization.Geometric.Descent
