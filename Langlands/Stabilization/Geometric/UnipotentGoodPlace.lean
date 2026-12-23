import Langlands.Stabilization.Geometric.HeckeTraceSystem
import Langlands.Stabilization.Geometric.UnipotentFlagTransport
import Langlands.Stabilization.Geometric.UnipotentRawExpansion

/-! # Removing one good finite place in the unipotent comparison

All levels use the same added place. The ordinary expansion supplies the
rows and the enlarged Hecke calculation supplies stability of the sources
before the flag rearrangement is made.
-/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientCase

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}

/-- Inputs at a single level, including the unprojected orbital expansions
and the trace data on the enlarged Hecke spaces. -/
structure StableLevel.PlaceInputs (R : StableLevel A p S) : Prop where
  identity : A.ζ.IsUnipotentPart A.V p
  restriction : ∀ i, (R.L.levi i).RestrictionLaws
  finite : {j | (⟨p, j⟩ : A.D.Γ) ∈ R.L.Γ}.Finite
  elliptic : R.X.full.EllipticInputs ∧ ∀ i, (R.X.sub i).EllipticInputs
  products : R.X.full.ProductLaws R.Q.full ∧ ∀ i, (R.X.sub i).ProductLaws (R.Q.sub i)
  ordinary : Nonempty R.TestData
  stability : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs
  traces : R.X.full.HasHeckeTrace ∧ ∀ i, (R.X.sub i).HasHeckeTrace

/-- At the common set `V ∪ {q}`, every identity part is covered. Each
proper auxiliary is at the same original and enlarged sets. The transport
of stable source terms is required only after proving their stability. -/
structure GoodPlaceData (A : CoefficientCase.{u,v,w,r} F) (q : FinitePlace F) where
  newPlace : Sum.inr q ∉ A.V
  contains : ∀ {B : CoefficientCase.{u,v,w,r} F} {p : B.ζ.Part B.V},
    StableLevel B p (insert (Sum.inr q) A.V) → Prop
  covers : ∀ p, A.ζ.IsUnipotentPart A.V p →
    ∃ R : StableLevel A p (insert (Sum.inr q) A.V), contains R
  inputs : ∀ {B : CoefficientCase.{u,v,w,r} F} {p : B.ζ.Part B.V}
    (R : StableLevel B p (insert (Sum.inr q) A.V)), contains R → B.V = A.V ∧ R.PlaceInputs
  closed : ∀ {B : CoefficientCase.{u,v,w,r} F} {p : B.ζ.Part B.V}
    (R : StableLevel B p (insert (Sum.inr q) A.V)), contains R →
    ∃ (H : B.IdentityAuxiliaries p)
      (K : ∀ e, StableLevel (H.aux e) (H.q e) (insert (Sum.inr q) A.V)),
      (∀ e, contains (K e)) ∧ ((∀ x, R.Q.StableSource x) →
        (∀ e x, (K e).Q.StableSource x) → Nonempty (H.Transport R K q))

local instance (E : EllipticRepresentatives.{u,v,w,r} F) : Fintype E.Index :=
  letI := E.finite
  Fintype.ofFinite _

namespace GoodPlaceData

variable {q : FinitePlace F} (D : A.GoodPlaceData q)
    (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hrange : CoefficientRangeStatement.{u,v,w,r})
    (hvan : UnipotentVanishingStatement.{u,v,w,r,v,w,r,v,w,r,u})
    (hhecke : HeckeCoefficientComparisonStatement.{u,v,w,r})

include hrec hrange hvan hhecke

theorem stableSource {B : CoefficientCase.{u,v,w,r} F} {p : B.ζ.Part B.V}
    (R : StableLevel B p (insert (Sum.inr q) A.V)) (hR : D.contains R) :
    ∀ x, R.Q.StableSource x := by
  have h := (D.inputs R hR).2
  have hq : Sum.inr q ∈ insert (Sum.inr q) A.V := Finset.mem_insert_self ..
  exact R.Q.stableSource_of_comparison hrec h.elliptic
    ⟨h.traces.1.comparison hrec hrange hvan hhecke q hq,
      fun i => (h.traces.2 i).comparison hrec hrange hvan hhecke q hq⟩

include D

theorem unipotentComparison (hgen : InvariantGenerationStatement.{u,v,w,r})
    (hraw : UnipotentReturnStatement.{u,u,u,u})
    (htest : UnipotentTestReturnStatement.{u,v,w,r,u,u,u})
    (hweyl : LeviRearrangementStatement.{u,u,u,u})
    (hsingle : UnramifiedLeviSingleStatement.{u,u,u})
    (hspan : A.G.toMultipleGroup.IsQuasiSplit → A.D.StableSpan) :
    A.C.UnipotentComparison := by
  let L : ReturnRange.{u,v,w,r} F (insert (Sum.inr q) A.V) := {
    contains := D.contains
    inputs := by
      intro B p R hR
      obtain ⟨hV, h⟩ := D.inputs R hR
      obtain ⟨T⟩ := h.ordinary
      exact ⟨hV ▸ Finset.subset_insert _ _, h.identity, h.restriction, h.finite, h.elliptic,
        h.products, T.rows hraw htest h.identity h.elliptic, h.stability⟩
    closed := by
      intro B p R hR
      obtain ⟨H, K, hK, hT⟩ := D.closed R hR
      obtain ⟨T⟩ := hT (D.stableSource hrec hrange hvan hhecke R hR)
        (fun e => D.stableSource hrec hrange hvan hhecke (K e) (hK e))
      exact ⟨H, K, hK, ⟨T.reindexing hweyl hsingle⟩⟩ }
  have hL : L.HasHeckeTraces := by
    intro B p R hR
    exact (D.inputs R hR).2.traces
  exact L.unipotentComparison hrec hgen
    (hL.enlargedComparison hrec hrange hvan hhecke q (Finset.mem_insert_self ..)) D.covers hspan

end GoodPlaceData
end Langlands.Stabilization.Geometric.CoefficientCase
