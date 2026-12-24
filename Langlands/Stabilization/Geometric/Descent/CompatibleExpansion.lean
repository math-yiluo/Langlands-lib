import Langlands.Stabilization.Geometric.Descent.RawProjection
import Langlands.Stabilization.Geometric.Descent.InvariantDescent

/-! # Simultaneous choice of representatives for invariant descent -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.InvariantSum

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {a : RawInvariant χ S} {Z : InvariantSum.{u,v,w,r} A e K}

/-- Unipotent data at each contributing class, specified independently of
any choice of representatives in the expansion at the ambient label. -/
structure CompleteRows (Z : InvariantSum.{u,v,w,r} A e K) (a : RawInvariant χ S) where
  rows : ∀ c (h : Z.weight c ≠ 0), (Z.term c h).Rows K
  complete : ∀ c h, (rows c h).Complete
  raw : ∀ c h b, a.Realized ((rows c h).row b)

namespace CompleteRows

variable (W : Z.CompleteRows a) (hc : RationalComponentRatioStatement.{u})
    (hK : ∀ i, HyperspecialOutside S (K i))

include hc hK in
theorem replace (Y : InvariantExpansion A e K) (ha : ∀ j, a.Realized (Y.row j)) (j : Y.I) :
    ∃ y : InvariantRow A, SameRationalClass q S K (Y.row j).key y.key ∧
      y.rep.pair.Meets S (K y.rep.i) ∧ a.Realized y ∧
      ∀ h : Z.weight (Y.index j) ≠ 0, ∃ b, (W.rows (Y.index j) h).row b = y := by
  by_cases h : Z.weight (Y.index j) = 0
  · exact ⟨Y.row j, .refl _, Y.meets j, ha j, fun hn => (hn h).elim⟩
  · let c := Y.index j
    obtain ⟨b, he, hm⟩ := (W.rows c h).representative hc (hK _) (Z.bounded c h)
      (W.complete c h) (Y.row j) (Y.label j) (Y.meets j) (Z.atClass c h).symm
    exact ⟨_, he, hm, W.raw c h b, fun _ => ⟨b, rfl⟩⟩

include W hc hK in
theorem exists_expansion (ha : a.Projection C e K) :
    ∃ Y : InvariantExpansion A e K, Z.Compatible Y ∧ Y.Projects C := by
  obtain ⟨Y, hy⟩ := ha.finite
  choose f hr hm hf hw using W.replace hc hK Y hy
  let Y' := Y.changeRows hc f hr hm
  refine ⟨Y', ⟨?_, ?_⟩, ha.projects Y' hf⟩
  · intro j
    have he : (Y'.row j).raw = a (Y'.row j).rep (Y'.row j).measure := hf j
    rw [he]
    exact ha.support _ (Y'.label j) (Y'.meets j)
  · intro c h
    refine ⟨W.rows c h, ?_⟩
    intro j hj
    have he : Y.index j = c := (Y.changeRows_index hc f hr hm j).symm.trans
      (hj.trans (Z.atClass c h))
    subst c
    exact hw j h

include W hc hK in
theorem descent (hd : InvariantDescentStatement.{u,v,w,r}) (ha : a.Projection C e K)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (he : e ∈ A.Γell) (hadm : A.admissibleΓ e) :
    (Function.support fun c => Z.weight c * Z.inner c).Finite ∧ C.aEll e = Z.value := by
  obtain ⟨Y, hy, hp⟩ := W.exists_expansion hc hK ha
  exact hd F G Q q S χ T A C e he hadm K Z Y hy hc hS hK hp

end CompleteRows
end Langlands.Stabilization.Geometric.Descent.InvariantSum
