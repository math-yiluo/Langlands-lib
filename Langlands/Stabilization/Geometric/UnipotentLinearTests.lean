import Langlands.Stabilization.Geometric.UnipotentPositionTests
import Langlands.Stabilization.Geometric.LeviConstantPlaces
import Langlands.Stabilization.Geometric.RealizedTransfersProof

/-! # Linear choices for the two orders of restriction and transfer -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F]

namespace RealizedTransfer

variable {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {V : Finset (Place F)} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    {c : ProperClass S V} (A : RealizedTransfer D c)

/-- A linear selection of pairs in the span of locally matching tensors. -/
theorem linear_pairs (H : A.data.matrix.LocalTransfer) (hs : Function.Surjective A.src) :
    ∃ (u : T.space →ₗ[ℂ] A.setup.source.At V) (v : T.space →ₗ[ℂ] A.setup.target.At V),
      ∀ f, A.src (u f) = f ∧ (u f,v f) ∈ A.data.matrix.family.finitePairs (blocks V) := by
  let B := A.data.matrix.family.finitePairs (blocks V)
  let l := (LinearMap.fst ℂ (A.setup.source.At V) (A.setup.target.At V)).comp B.subtype
  let r := (LinearMap.snd ℂ (A.setup.source.At V) (A.setup.target.At V)).comp B.subtype
  have he : Function.Surjective (A.src.comp l) := by
    intro f
    obtain ⟨u,v,hu,hv⟩ := A.finite_match H hs f
    exact ⟨⟨(u,v),hv⟩,hu⟩
  obtain ⟨s,h⟩ := (A.src.comp l).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr he)
  exact ⟨l.comp s,r.comp s,fun f => ⟨DFunLike.congr_fun h f,(s f).property⟩⟩

theorem linear_match (H : A.data.matrix.LocalTransfer) (hs : Function.Surjective A.src) :
    ∃ L : T.space →ₗ[ℂ] A.tests.space, ∀ f, A.Match f (L f) := by
  obtain ⟨u,v,h⟩ := A.linear_pairs H hs
  exact ⟨A.tgt.comp v,fun f => ⟨u f,v f,(h f).1,
    ⟨A.good,A.data.matrix.family.finitePairs_match (h f).2⟩,by simp⟩⟩

/-- The selection can be replaced by any local transfers on a pure input. -/
theorem linear_match_pure {L : T.space →ₗ[ℂ] A.tests.space} (hL : ∀ f, A.Match f (L f))
    (x : ∀ i : ↥(blocks V), A.setup.source.Local i)
    (y : ∀ i : ↥(blocks V), A.setup.target.Local i)
    (h : ∀ i : ↥(blocks V), A.data.matrix.family.MatchesLocal i (x i) (y i)) :
    L (A.src (PiTensorProduct.tprod ℂ x)) - A.tgt (PiTensorProduct.tprod ℂ y) ∈
      A.basis.stablyNull :=
  A.match_unique (hL _) ⟨PiTensorProduct.tprod ℂ x,PiTensorProduct.tprod ℂ y,rfl,
    ⟨A.good,A.data.matrix.family.matchesAt_tprod h⟩,by simp⟩

end RealizedTransfer

variable {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V}

namespace LeviInduction

/-- The graph of equality against all invariant orbital coordinates. -/
def adjointPairs (I : LeviInduction A) : Submodule ℂ (A.T.space × I.M.T.space) :=
  ⨅ b : I.M.D.Γ, LinearMap.ker
    (((∑ k ∈ (I.finite b).toFinset, (I.indΓ b k).val).comp (LinearMap.fst ℂ _ _)) -
      ((I.M.D.invariant b).comp (LinearMap.snd ℂ _ _)))

theorem mem_adjointPairs (I : LeviInduction A) (f : A.T.space) (g : I.M.T.space) :
    (f,g) ∈ I.adjointPairs ↔ ∀ b, (∑ᶠ k, (I.indΓ b k).val f) = I.M.D.invariant b g := by
  rw [adjointPairs,Submodule.mem_iInf]
  apply forall_congr'
  intro b
  have he : Function.support (fun k => (I.indΓ b k).val f) ⊆ ↑(I.finite b).toFinset := by
    intro k hk
    simp only [Set.Finite.coe_toFinset,Set.mem_ofPred_eq]
    intro hz
    exact hk (by simp [hz])
  rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,LinearMap.comp_apply,
    LinearMap.comp_apply,LinearMap.sum_apply,finsum_eq_sum_of_support_subset _ he]
  rfl

theorem linear_term (I : LeviInduction A) (hs : I.SaturatedConstantTerm) :
    ∃ l : A.T.space →ₗ[ℂ] I.M.T.space, ∀ f, I.constantTerm f (l f) := by
  let L := (LinearMap.fst ℂ A.T.space I.M.T.space).comp I.adjointPairs.subtype
  have he : Function.Surjective L := by
    intro f
    obtain ⟨g,hg⟩ := I.exists_term f
    exact ⟨⟨(f,g),(I.mem_adjointPairs _ _).mpr (I.evaluates f g hg)⟩,rfl⟩
  obtain ⟨s,h⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr he)
  refine ⟨(LinearMap.snd ℂ A.T.space I.M.T.space).comp (I.adjointPairs.subtype.comp s),?_⟩
  intro f
  obtain ⟨g,hg⟩ := I.exists_term f
  refine hs _ _ _ hg fun b => (I.evaluates _ _ hg b).symm.trans ?_
  have hx : (s f).val.1 = f := DFunLike.congr_fun h f
  have hy := (I.mem_adjointPairs (s f).val.1 (s f).val.2).mp (s f).property b
  rw [hx] at hy
  exact hy

end LeviInduction

variable [DecidableEq (Place F)] {S : Finset (Place F)}

namespace CoefficientCase.StableLevel

structure Restriction (R : StableLevel A p S) where
  map : ∀ i, A.T.space →ₗ[ℂ] (R.L.levi i).M.T.space
  term : ∀ i f, (R.L.levi i).constantTerm f (map i f)

variable {R : StableLevel A p S}

def restrictionOfSaturated (h : ∀ i, (R.L.levi i).SaturatedConstantTerm) : R.Restriction :=
  ⟨fun i => ((R.L.levi i).linear_term (h i)).choose,
    fun i => ((R.L.levi i).linear_term (h i)).choose_spec⟩

def Restriction.terms (L : R.Restriction) (f : A.T.space) : R.ConstantTerms f :=
  ⟨fun i => L.map i f,fun i => L.term i f⟩

def Restriction.atLevi (L : R.Restriction) :
    ∀ i, A.T.space →ₗ[ℂ] (R.L.groupAt i).T.space :=
  WithTop.recTopCoe LinearMap.id L.map

theorem Restriction.testAt (L : R.Restriction) (f : A.T.space) :
    ∀ i, (L.terms f).testAt i = L.atLevi i f :=
  WithTop.recTopCoe rfl fun _ => rfl

end CoefficientCase.StableLevel

namespace CoefficientCase.IdentityAuxiliaries

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S}

structure LinearTests (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S) where
  base : R.Restriction
  transfer : ∀ e, A.T.space →ₗ[ℂ] (A.C.proper.aux e).tests.space
  matchAt : ∀ e f, (A.C.proper.aux e).Match f (transfer e f)
  aux : ∀ e, (K e).Restriction

def LinearTests.matched (U : H.LinearTests R K) (f : A.T.space) : H.Matched R K f where
  base := U.base.terms f
  test e := U.transfer e f
  law e := U.matchAt e f
  aux e := (U.aux e).terms (U.transfer e f)

end CoefficientCase.IdentityAuxiliaries
end Langlands.Stabilization.Geometric
