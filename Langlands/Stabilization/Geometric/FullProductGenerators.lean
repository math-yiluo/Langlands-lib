import Langlands.Stabilization.Geometric.MeasuredInnerTransport

/-! # All matching pairs as generators at the reference position -/
noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

namespace Langlands.Stabilization.Geometric

open CoefficientCase GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed
open RealizedTransfer.Level

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {W : Finset (Place F)} {A : CoefficientCase.{0,0,0,0} F}

theorem ProperProduct.inserted_finite (D : ProperProduct W)
    (t : D.P.tests × D.Q.tests) (ht : t ∈ insertedPairs D.P D.Q) :
    t.1.val ∈ finiteHecke D.ζ (W \ D.V) ∧
    t.2.val ∈ finiteHecke D.R.setup.targetCharacter (W \ D.V) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a,b,_,ha,hb⟩ := ht
    have hw (w) (h : Sum.inl w ∈ W \ D.V) := (Finset.mem_sdiff.mp h).2 (D.T.arch w)
    rw [ha,hb]
    exact ⟨LocalLabels.inserted_mem D.R.setup.sourceLevels D.ζ hw a,
      LocalLabels.inserted_mem D.R.setup.targetLevels D.R.setup.targetCharacter hw
        (fun j => TargetLevels.block D.R.setup j (b j))⟩
  | zero => exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  | add x y _ _ hx hy => exact ⟨Submodule.add_mem _ hx.1 hy.1,Submodule.add_mem _ hx.2 hy.2⟩
  | smul a x _ hx => exact ⟨Submodule.smul_mem _ a hx.1,Submodule.smul_mem _ a hx.2⟩

namespace CoefficientCase.Enlargement.ProperLift

variable {Y : A.Enlargement W} {E : AuxiliaryTransfer Y.D}
    {L : CoefficientFamilies.{0,0,0,0} E.basis} (D : ProperLift Y E L)
    (ho : Y.Coverage) (m : Y.Measures) (hi : LinearIndependent ℂ (heckeOrbital Y.P m.inclusion))
    {p : E.character.Part W} (hp : E.character.IsUnipotentPart W p)

/-- Both coordinates of a generator are specified. A source can occur
with several different matching targets. -/
def fullPairs : (D.rows ho m hi hp).PairData := by
  cases D with
  | level d =>
    refine {
      Index := ↥(insertedPairs d.P d.Q)
      source := fun t => t.val.1
      pairs := fun i => {
        measures := m
        source := fun t => t.val.1
        target := fun t => t.val.2
        spans := ?_
        values := ?_ }
      uniform := fun _ => rfl }
    · intro f hf
      obtain ⟨g,hg⟩ := inserted_covers d.localTransfer m.inclusion d.inclusion ⟨f,hf⟩
      exact Submodule.subset_span ⟨⟨_,hg⟩,rfl⟩
    · intro y k hd t
      exact (Realizes.properPairs d.dimension d.auxiliaryDimension d.principal d.I d.J d.coverage
        d.tensor hp i m hi d.realizes d.localTransfer d.surj d.rowsV d.rowsW d.inclusion
        d.toralV d.toralW ho).values y k hd t.val t.property

theorem full_finite : (D.fullPairs ho m hi hp).FiniteTests := by
  cases D with
  | level d =>
    exact ⟨fun t => (d.inserted_finite _ t.property).1,fun _ t => (d.inserted_finite _ t.property).2⟩

theorem full_realizes {M : UnramifiedLeviSplitting.{0,0,0}} {N : Finset M.Place}
    {l : M.endoClasses N} (i : (auxiliaryCase E L).StableIndices p)
    (e : M.classes N ≃ A.Z.unramifiedClasses A.V W)
    (h : D.HasRow hp i ((M.transferVector l).embDomain e.toEmbedding)) :
    ((D.fullPairs ho m hi hp).pairs i).RealizesRow e l := by
  cases D with
  | level d =>
    change AddedRow d.P d.J (d.target.present d.coverage d.tensor d.quasi hp i).added _ at h
    exact fun t => h _ t.property

end CoefficientCase.Enlargement.ProperLift

namespace CoefficientCase.StableLevel.Sources.ProductLift

variable {p : A.ζ.Part A.V} {R : StableLevel A p W} {M : CoefficientSystem.{0,0,0,0} F}
    {X : M.Resolved} {L : R.Sources} {z : R.Position} (T : L.ProductLift z) (P : L.ProductData X z)
    (m : (R.X.atLevi z.1).Measures)
    (hi : LinearIndependent ℂ (heckeOrbital (R.X.atLevi z.1).P m.inclusion))

def fullPairs : (T.rows P m hi).PairData := by
  cases T with
  | direct hs => exact Enlargement.directPairData P.rows hs P.quasi P.identity m
  | proper D => exact D.fullPairs P.rows m hi P.identity

theorem full_finite : (T.fullPairs P m hi).FiniteTests := by
  cases T with
  | direct hs => exact ⟨fun j => j.property,fun _ j => j.property⟩
  | proper D => exact D.full_finite _ m hi P.identity

theorem full_realizes {U : UnramifiedLeviSplitting.{0,0,0}} {V : Finset U.Place}
    {l : U.endoClasses V} (i : P.block.Index) (e : U.classes V ≃ R.boundedAt z.1)
    (h : T.HasRow P i ((U.transferVector l).embDomain e.toEmbedding)) :
    ((T.fullPairs P m hi).pairs i).RealizesRow e l := by
  cases T with
  | direct hs => exact Enlargement.direct_realizes P.rows hs P.quasi P.identity i m e h
  | proper D => exact D.full_realizes P.rows m hi P.identity i e h

end CoefficientCase.StableLevel.Sources.ProductLift
end Langlands.Stabilization.Geometric
