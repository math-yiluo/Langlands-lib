import Langlands.Stabilization.Geometric.UnipotentFlagOrbits
import Langlands.Stabilization.Geometric.UnipotentFlagStability
import Langlands.Stabilization.Geometric.UnipotentLevel

/-! # Returning the unipotent coefficient comparison to the original places -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}

local instance (E : EllipticRepresentatives.{u,v,w,r} F) : Fintype E.Index :=
  letI := E.finite
  Fintype.ofFinite _

namespace CoefficientCase

/-- Conditions on the invariant expansion, transfer of products and local
stability for one identity part. -/
structure StableLevel.ReturnInputs (R : StableLevel A p S) : Prop where
  places : A.V ⊆ S
  identity : A.ζ.IsUnipotentPart A.V p
  restriction : ∀ i, (R.L.levi i).RestrictionLaws
  finite : {j | (⟨p, j⟩ : A.D.Γ) ∈ R.L.Γ}.Finite
  elliptic : R.X.full.EllipticInputs ∧ ∀ i, (R.X.sub i).EllipticInputs
  products : R.X.full.ProductLaws R.Q.full ∧ ∀ i, (R.X.sub i).ProductLaws (R.Q.sub i)
  rows : ∀ γ ∈ A.D.Γunip, R.X.UnipotentFormulaAt R.W γ
  stability : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs

/-- A range of levels at a common enlargement. The smaller levels must belong
to the same range and supply the flag indices of the reindexing. -/
structure ReturnRange (F : Type u) [Field F] [NumberField F] [DecidableEq (Place F)]
    (S : Finset (Place F)) where
  contains : ∀ {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V}, StableLevel A p S → Prop
  inputs : ∀ {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} (R : StableLevel A p S),
    contains R → R.ReturnInputs
  closed : ∀ {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} (R : StableLevel A p S),
    contains R → ∃ (H : A.IdentityAuxiliaries p) (K : ∀ e, StableLevel (H.aux e) (H.q e) S),
      (∀ e, contains (K e)) ∧ Nonempty (H.Reindexing R K)

namespace ReturnRange

variable (J : ReturnRange.{u,v,w,r} F S)

/-- The comparison is needed on the enlarged full groups and their Levis. -/
def EnlargedComparison : Prop :=
  ∀ {B : CoefficientCase.{u,v,w,r} F} {q : B.ζ.Part B.V} (R : StableLevel B q S),
    J.contains R → R.X.full.C.UnipotentComparison ∧ ∀ i, (R.X.sub i).C.UnipotentComparison

/-- Every identity part of the specified original case occurs. -/
def Covers (A : CoefficientCase.{u,v,w,r} F) : Prop :=
  ∀ p, A.ζ.IsUnipotentPart A.V p → ∃ R : StableLevel A p S, J.contains R

theorem stableSource (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hU : J.EnlargedComparison) (R : StableLevel A p S) (hR : J.contains R) :
    ∀ x, R.Q.StableSource x :=
  R.Q.stableSource_of_comparison hrec (J.inputs R hR).elliptic (hU R hR)

/-- The old elliptic vector splits into the proper sum and the distinguished
contribution. Rank induction supplies every proper auxiliary identity. -/
theorem vector_eq (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hgen : InvariantGenerationStatement.{u,v,w,r}) (hU : J.EnlargedComparison)
    (R : StableLevel A p S) (hR : J.contains R) :
    A.C.ellipticVector p = A.C.properSum elliptic p + R.contribution := by
  suffices ∀ n, ∀ {B : CoefficientCase.{u,v,w,r} F} {q : B.ζ.Part B.V}
      (T : StableLevel B q S), J.contains T → B.G.inductionRank < n →
        B.C.ellipticVector q = B.C.properSum elliptic q + T.contribution from
    this _ R hR (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero =>
    intro B q T hT hn
    exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    intro B q T hT hn
    obtain ⟨H, K, hK, ⟨I⟩⟩ := J.closed T hT
    have hu := J.inputs T hT
    rw [T.X.ellipticVector_eq_block T.W hgen hu.restriction hu.elliptic q hu.identity hu.finite
      (fun γ hγ => (hu.rows γ hγ).2.2)]
    refine H.block_eq_flags T K I hu.identity hu.elliptic hu.products
      (J.stableSource hrec hU T hT) (fun e => J.stableSource hrec hU (K e) (hK e)) ?_
    intro e
    have hl : (H.aux e).G.inductionRank < B.G.inductionRank := (hrec B.C).1 e
    have he := ih (K e) (hK e) (lt_of_lt_of_le hl (Nat.le_of_lt_succ hn))
    have hq : (H.aux e).G.toMultipleGroup.IsQuasiSplit := (B.C.proper.aux e).quasiSplit
    rw [(K e).contribution_eq hq, add_comm] at he
    exact sub_eq_iff_eq_add.mpr he

theorem unipotentResidual (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hgen : InvariantGenerationStatement.{u,v,w,r}) (hU : J.EnlargedComparison)
    (hA : J.Covers A) : A.C.UnipotentResidual := by
  intro p hp f hf
  obtain ⟨R, hR⟩ := hA p hp
  rw [J.vector_eq hrec hgen hU R hR]
  change (A.C.properSum elliptic p).val f + R.contribution.val f = _
  rw [R.contribution_apply (J.inputs R hR).stability (J.stableSource hrec hU R hR) f hf,
    add_zero]

theorem unipotentComparison (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hgen : InvariantGenerationStatement.{u,v,w,r}) (hU : J.EnlargedComparison)
    (hA : J.Covers A) (hspan : A.G.toMultipleGroup.IsQuasiSplit → A.D.StableSpan) :
    A.C.UnipotentComparison :=
  (J.unipotentResidual hrec hgen hU hA).unipotentComparison hspan

end ReturnRange
end CoefficientCase
end Langlands.Stabilization.Geometric
