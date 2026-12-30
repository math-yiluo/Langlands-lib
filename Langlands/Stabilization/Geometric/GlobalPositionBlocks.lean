import Langlands.Stabilization.Geometric.GlobalWeylTests
import Langlands.Stabilization.Geometric.UnipotentTensorTests
import Langlands.Stabilization.Geometric.UnipotentInductionProof

/-! # Stable blocks at the enlarged Weyl positions -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

namespace Langlands.Stabilization.Geometric

open CoefficientCase CoefficientCase.IdentityAuxiliaries

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace CoefficientCase.StableLevel

variable {R : StableLevel A p S}

/-- A residual position needs a quasisplit Levi. -/
def Allowed (R : StableLevel A p S) (z : R.Position) : Prop :=
  z.2 = none → (R.L.groupAt z.1).G.toMultipleGroup.IsQuasiSplit

theorem LeviLists.allowed_old (Y : R.LeviLists) (h : A.V ⊆ S) (x : Y.Old) :
    R.Allowed (Y.old h x) := by
  rcases x with ⟨⟨i,_ | e⟩,hx⟩
  · exact fun _ => hx rfl
  · intro he
    change some _ = none at he
    contradiction

theorem AllCoverage.atLevi (h : R.AllCoverage) : ∀ i, (R.X.atLevi i).Coverage :=
  WithTop.recTopCoe h.1 h.2

namespace Sources

variable {L : R.Sources}

/-- The lower families come from the same resolved system at every Levi. -/
structure Enlarged (L : R.Sources) (X : M.Resolved) : Prop where
  member : ∀ i, (R.X.atLevi i).atLevel ∈ X.cases
  lower : ∀ i, L.lowerAt i = X.lowerFamilies (member i)
  quasi : A.G.toMultipleGroup.IsQuasiSplit → ∀ i, (R.L.groupAt i).G.toMultipleGroup.IsQuasiSplit

namespace Enlarged

variable (E : L.Enlarged X)

include E in
theorem source (z : R.Position) : L.atPosition z ∈ X.cases := by
  rcases z with ⟨i,_ | e⟩
  · exact E.member i
  · change (R.X.atLevi i).atLevel.auxiliary e ((L.lowerAt i).C e) ∈ X.cases
    rw [E.lower]
    exact X.auxiliary_mem (E.member i) e

include E in
theorem distinguished (hc : R.AllCoverage) (hq : A.G.toMultipleGroup.IsQuasiSplit)
    (i : WithTop R.L.Index) : Distinguished (R := R) X i :=
  ⟨E.member i,E.quasi hq i,hc.atLevi i⟩

def product (hc : R.AllCoverage) (hm : ∀ {B}, B ∈ X.cases → B.C.proper.Matches)
    (ht : ∀ {B}, B ∈ X.cases → B.V = S → ∀ e, (B.C.proper.aux e).ToralImages)
    (z : R.Position) (hz : R.Allowed z) : L.ProductData X z where
  part := ((L.atPosition z).ζ.existsUnique_unipotentPart _).exists.choose
  identity := ((L.atPosition z).ζ.existsUnique_unipotentPart _).exists.choose_spec
  member := E.source z
  quasi := by
    rcases z with ⟨i,_ | e⟩
    · exact hz rfl
    · exact ((R.X.atLevi i).C.proper.aux e).quasiSplit
  rows := hc.atLevi z.1
  transfer := hm (E.member z.1)
  toral := ht (E.member z.1) rfl

end Enlarged
end Sources
end CoefficientCase.StableLevel

namespace CoefficientSystem.Resolved.RawFamilies.IdentityFamily

variable {P : X.RawFamilies} {hl : UnipotentRawLiftsStatement.{0,0,0,0,0}}
    {hf : UnipotentFactorizationStatement.{0,0,0,0,0}}
    {hr : UnipotentRestrictionStatement.{0,0,0,0,0,0}}
    (D : P.IdentityFamily hl hf hr S) (hi : UnipotentInductionStatement.{0,0,0,0})
    (c : X.AtIdentity S A p) (v : FinitePlace F) (h : D.Ready c v)
    (k : ∀ e, D.Ready (D.down hi c e) v)

theorem enlarged : (D.source hi c v h).Enlarged X where
  member := WithTop.recTopCoe (D.interval c v h.1 h.2.1 h.2.2).full.member
    (fun i => ((D.interval c v h.1 h.2.1 h.2.2).sub i).member)
  lower := WithTop.recTopCoe rfl (fun _ => rfl)
  quasi hq := WithTop.recTopCoe hq ((D.original c).L.quasiSplit hq)

local notation "R" => D.level hi c v h
local notation "K" => (fun e => D.level hi (D.down hi c e) v (k e))
local notation "H" => D.aux hi c

theorem flagData (hc : (R).AllCoverage) (hk : ∀ e, (K e).AllCoverage)
    (z : (H).FlagPosition R K) (hz : groupDatum z = none → A.G.toMultipleGroup.IsQuasiSplit) :
    Sources.FlagData X z := by
  rcases z with ⟨e,i⟩ | i
  · exact (D.enlarged hi (D.down hi c e) v (k e)).distinguished (hk e)
      (A.C.proper.aux e).quasiSplit i
  · exact ⟨(D.enlarged hi c v h).distinguished hc (hz rfl) i,hz rfl⟩

end CoefficientSystem.Resolved.RawFamilies.IdentityFamily

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    {Y : R.LeviLists} {G : Y.Original} {C : G.Comparison q (H.FlagPosition R K)}

namespace Normalization

variable (N : C.Normalization)

theorem allowed (z : C.family.LeviPositions) : R.Allowed (N.positions.levi z) := by
  have hz : N.positions.levi z ∈ Set.range C.actions.productIndex := ⟨z,rfl⟩
  rw [C.product_range] at hz
  obtain ⟨x,hx⟩ := hz
  exact hx ▸ Y.allowed_old G.level x

/-- Transfer and toral hypotheses are imposed at the enlarged places.
The residual condition on flags is checked at the marked pairs. -/
structure Fibres (L : H.Sources R K) (X : M.Resolved) : Prop where
  base : L.base.Enlarged X
  coverage : R.AllCoverage
  transfer : ∀ {B}, B ∈ X.cases → B.C.proper.Matches
  toral : ∀ {B}, B ∈ X.cases → B.V = S → ∀ e, (B.C.proper.aux e).ToralImages
  flags : ∀ z : H.FlagPosition R K, (groupDatum z = none → A.G.toMultipleGroup.IsQuasiSplit) →
    IdentityAuxiliaries.Sources.FlagData X z
  residual : ∀ b i, C.entry b i = none → A.G.toMultipleGroup.IsQuasiSplit

namespace Fibres

variable (J : Fibres (C := C) L X)

def atProduct (z : R.Position) (hz : R.Allowed z) : L.base.ProductData X z :=
  J.base.product J.coverage J.transfer J.toral z hz

include N J in
theorem atMark (b : G.Classes) (i : (C.row b).ι.Classes) (x) :
    IdentityAuxiliaries.Sources.FlagData X ((C.marks b i).index x) :=
  J.flags _ fun h => J.residual b i ((N.flagMove b i x).2.symm.trans h)

include J in
theorem atFlag (z : C.family.GroupPositions) :
    IdentityAuxiliaries.Sources.FlagData X (N.positions.group z) :=
  J.flags _ fun h => J.residual z.1.1 z.1.2 ((N.datum z).symm.trans h)

end Fibres
end Normalization
end CoefficientCase.StableLevel.LeviLists.Original.Comparison

namespace CoefficientSystem.Resolved.RawFamilies.IdentityFamily

open StableLevel.LeviLists.Original.Comparison.Normalization

variable {P : X.RawFamilies} {hl : UnipotentRawLiftsStatement.{0,0,0,0,0}}
    {hf : UnipotentFactorizationStatement.{0,0,0,0,0}}
    {hr : UnipotentRestrictionStatement.{0,0,0,0,0,0}}
    (D : P.IdentityFamily hl hf hr S) (hi : UnipotentInductionStatement.{0,0,0,0})
    (c : X.AtIdentity S A p) (v : FinitePlace F) (h : D.Ready c v)
    (k : ∀ e, D.Ready (D.down hi c e) v)

theorem fibres {Y : (D.level hi c v h).LeviLists} {G : Y.Original}
    (C : G.Comparison v ((D.aux hi c).FlagPosition (D.level hi c v h)
      (fun e => D.level hi (D.down hi c e) v (k e))))
    (hc : (D.level hi c v h).AllCoverage)
    (hk : ∀ e, (D.level hi (D.down hi c e) v (k e)).AllCoverage)
    (hm : ∀ {B}, B ∈ X.cases → B.C.proper.Matches)
    (ht : ∀ {B}, B ∈ X.cases → B.V = insert (Sum.inr v) S → ∀ e, (B.C.proper.aux e).ToralImages)
    (hs : ∀ b i, C.entry b i = none → A.G.toMultipleGroup.IsQuasiSplit) :
    Fibres (C := C) (D.sources hi c v h k) X :=
  ⟨D.enlarged hi c v h,hc,hm,ht,D.flagData hi c v h k hc hk,hs⟩

end CoefficientSystem.Resolved.RawFamilies.IdentityFamily

end Langlands.Stabilization.Geometric
