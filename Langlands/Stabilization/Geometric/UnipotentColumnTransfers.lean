import Langlands.Stabilization.Geometric.UnipotentIndexEvaluations
import Langlands.Stabilization.Geometric.UnipotentIdentityFamily

/-! Recover restriction columns from stable representatives on a spanning set of tests. -/

noncomputable section
open Filter Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric

open CoefficientCase CoefficientCase.IdentityAuxiliaries

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {p : A.ζ.Part A.V}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

namespace CoefficientCase.IdentityAuxiliaries.SourceGeometry

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    (D : SourceGeometry X L) (q : FinitePlace F)

/-- For each mark, match all old-place factors with one stable test and
index. Outside the two embeddings allow a vanishing factor on either side. -/
structure Transfers {f : A.T.space} (T : H.Matched R K f) where
  target : D.E.Mark D.I → Option (StableFactor F)
  product : ∀ m i, (T.base.indexFactor (D.product ⟨m,i⟩)).Represents (target m)
  flag : ∀ z i, (T.indexFactor (D.flag ⟨z,i⟩)).Represents (target z.1)
  outsideProduct : ∀ a, a ∉ Set.range D.product →
    Nonempty (RamifiedIntegral q (R.indexRow a).value) ∨ (T.base.indexFactor a).Represents none
  outsideFlag : ∀ a, a ∉ Set.range D.flag →
    H.indexStable R K a = 0 ∨ (T.indexFactor a).Represents none

/-- A choice of matched tests and constant terms can depend on the test. -/
def tests : Set A.T.space := {f | ∃ T : H.Matched R K f, Nonempty (D.Transfers q T)}

variable {D q} (ht : H.TestLaws R K) (hs : Submodule.span ℂ (D.tests q) = ⊤)

include ht hs in
theorem columns : D.Columns q := by
  have ext (x y : A.D.U p) (h : ∀ (f : A.T.space) (T : H.Matched R K f),
      D.Transfers q T → x.val f = y.val f) : x = y := by
    apply Subtype.ext
    apply LinearMap.ext_on hs
    rintro f ⟨T,⟨P⟩⟩
    exact h f T P
  refine ⟨?_,?_,?_,?_⟩
  · intro m i j
    have he : R.indexVector (D.product ⟨m,i⟩) =
        R.indexVector (D.product ⟨m,D.E.productBase m.1⟩) := by
      apply ext
      intro f T P
      rw [T.base.index_eval ht.supported,T.base.index_eval ht.supported,
        (P.product m i).eval_eq,(P.product m _).eval_eq]
    rw [← R.repr_indexVector,← R.repr_indexVector,he]
  · intro z i j
    have he : H.flagVector R K (D.flag ⟨z,i⟩) =
        R.indexVector (D.product ⟨z.1,D.E.productBase z.1.1⟩) := by
      apply ext
      intro f T P
      rw [T.index_eval ht,T.base.index_eval ht.supported,
        (P.flag z i).eval_eq,(P.product z.1 _).eval_eq]
    rw [← H.repr_flagVector,← R.repr_indexVector,he]
  · intro a ha
    refine or_iff_not_imp_left.mpr fun hn => ?_
    have he : R.indexVector a = 0 := by
      apply ext
      intro f T P
      exact (T.base.index_eval ht.supported a).trans
        ((P.outsideProduct a ha).resolve_left hn).eval_eq
    intro j
    rw [← R.repr_indexVector,he,map_zero]
    rfl
  · intro a ha
    refine or_iff_not_imp_left.mpr fun hn => ?_
    have he : H.flagVector R K a = 0 := by
      apply ext
      intro f T P
      exact (T.index_eval ht a).trans ((P.outsideFlag a ha).resolve_left hn).eval_eq
    intro j
    rw [← H.repr_flagVector,he,map_zero]
    rfl

end CoefficientCase.IdentityAuxiliaries.SourceGeometry

namespace CoefficientSystem.Resolved.RawFamilies.IdentityFamily

variable {H : X.RawFamilies} {hl : UnipotentRawLiftsStatement.{u,v,w,r,u}}
    {hf : UnipotentFactorizationStatement.{u,v,w,r,u}}
    {hr : UnipotentRestrictionStatement.{u,v,w,r,u,u}}
    (D : H.IdentityFamily hl hf hr S) (hi : UnipotentInductionStatement.{u,v,w,r})
    (b : X.AtIdentity S A p) (q : FinitePlace F) (h : D.Ready b q)

theorem stability (ht : TransferRowsStatement.{u}) (hs : A.G.toMultipleGroup.IsQuasiSplit) :
    (D.level hi b q h).StabilityInputs := by
  let E := D.interval b q h.1 h.2.1 h.2.2
  let M := (D.original b).L
  exact ⟨E.full.tensor D.hecke b.member ht hs,fun i =>
    ⟨(E.sub i).tensor D.hecke (M.member i) ht (M.quasiSplit hs i), M.stable hs i,
      M.supported_identity hi b.identity i⟩⟩

theorem testLaws (k : ∀ e, D.Ready (D.down hi b e) q)
    (ht : TransferRowsStatement.{u}) (hm : A.C.proper.Matches) :
    (D.aux hi b).TestLaws (D.level hi b q h) (fun e => D.level hi (D.down hi b e) q (k e)) := by
  refine ⟨(D.original b).L.supported_identity hi b.identity,hm,
    fun e => (D.toral b e).preservesIdentity.mapsPart b.identity ((D.aux hi b).unipotent e),?_,?_⟩
  · intro e
    have hs := (A.C.proper.aux e).quasiSplit
    exact (D.hecke.normalization (X.auxiliary_mem b.member e) hs).stableSpan
      (D.hecke.basis (X.auxiliary_mem b.member e) hs)
  · exact fun e => D.stability hi (D.down hi b e) q (k e) ht (A.C.proper.aux e).quasiSplit

/-- Check transfer only on a spanning family. Neither the family nor the
choice of matched tests has to be uniform in the added place. -/
theorem classes_of_transfers (ht : TransferRowsStatement.{u})
    (hm : ∀ {B a}, X.AtIdentity S B a → B.C.proper.Matches)
    (hu : ∀ {B a} (c : X.AtIdentity S B a), ∀ᶠ v in cofinite, ∀ (hc : D.Ready c v)
      (kc : ∀ e, D.Ready (D.down hi c e) v), ∃ G : SourceGeometry X (D.sources hi c v hc kc),
      Submodule.span ℂ (G.tests v) = ⊤ ∧ ∀ i, Nonempty (G.ExtensionClasses v i)) :
    D.HasClasses hi := by
  intro B a c
  filter_upwards [hu c] with v hv
  intro hc kc
  obtain ⟨G,hg,hE⟩ := hv hc kc
  exact ⟨G,SourceGeometry.columns (D.testLaws hi c v hc kc ht (hm c)) hg,hE⟩

end CoefficientSystem.Resolved.RawFamilies.IdentityFamily
end Langlands.Stabilization.Geometric
