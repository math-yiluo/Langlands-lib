import Langlands.Stabilization.Geometric.UnipotentFibreSelection
import Langlands.Stabilization.Geometric.UnipotentVisibleLabels
import Langlands.Stabilization.Geometric.UnipotentIdentityBasis

/-! # Stable identity coordinates at product and flag positions -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open CoefficientCase PlaceProjection OrbitalLevis

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {S : Finset (Place F)} {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace CoefficientSystem.Resolved

/-- The stable elliptic indices of a quasi-split case over the identity. -/
structure StableBlock (X : M.Resolved) (S : Finset (Place F)) where
  B : CoefficientCase.{0,0,0,0} F
  part : B.ζ.Part B.V
  atIdentity : X.AtIdentity S B part
  quasi : B.G.toMultipleGroup.IsQuasiSplit

abbrev StableBlock.Index (U : X.StableBlock S) := U.B.StableIndices U.part

def StableBlock.label (U : X.StableBlock S) : U.Index → StableLeviLabel.{0,0,0,0} F S :=
  U.B.identityLabel U.atIdentity.places U.quasi U.part U.atIdentity.identity

end CoefficientSystem.Resolved

namespace CoefficientCase.Enlargement

/-- All the rows needed for extended factorization at the identity. -/
structure Coverage (Y : A.Enlargement S) : Prop where
  products : Y.OrdinaryProducts
  independent : LinearIndependent ℂ Y.P.orbital
  spans : Y.SpansOrbital

theorem coverage_of_measures (H : X.RawFamilies) (ha : A ∈ X.cases)
    (hc : ConjugacyMeasureStatement.{0}) {Y : A.Enlargement S}
    (ht : finiteHecke A.ζ (S \ A.V) ≤ Y.P.tests)
    (m : ∀ k, MeasuredClass k ((Y.P.orbital k).comp (Submodule.inclusion ht)))
    (B : ∀ k, Y.TransferBlock k) (htp : ∀ δ l, Y.TensorPart δ.1 (Y.I.productE δ l).1) :
    Y.Coverage := by
  have hi := (H.source ha).independent hc (fun v => (Finset.mem_sdiff.mp v.property).2)
    Y.P.stabilizer ht Y.P.orbital m
  exact ⟨ordinaryProducts_of_tensorParts hi htp,hi,fun k => (B k).mem_span hi⟩

/-- A distinguished datum has the full stable elliptic fibre. For this
step there is no need to compare any proper transfers at the level. -/
def fullEquiv (Y : A.Enlargement S) (L : Y.atLevel.LowerFamilies)
    (q : A.ζ.Part S) (hq : A.ζ.IsUnipotentPart S q) (h : Y.Coverage)
    (hs : Y.atLevel.G.toMultipleGroup.IsQuasiSplit) :
    Y.atLevel.StableIndices q ≃ ↥(Y.labelSet L q none) := by
  have mem (d : Y.atLevel.StableIndices q) :
      (⟨⟨q,d.val⟩,d.property.2⟩ : ↥Y.D.Δ) ∈ Y.labelSet L q none := by
    refine (Y.mem_labelSet_none L q hq _).mpr ⟨hs,d.property,rfl,?_⟩
    obtain ⟨x,k,he,_⟩ := (h.products.splits_iff h.independent h.spans L q hq none
      ⟨⟨q,d.val⟩,d.property.2⟩).mpr ⟨_,rfl,rfl⟩
    exact ⟨(x,k),(Option.some.inj he).symm⟩
  refine Equiv.ofBijective (fun d => ⟨⟨⟨q,d.val⟩,d.property.2⟩,mem d⟩) ⟨?_,?_⟩
  · intro a b he
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj
      (congrArg (fun d : ↥(Y.labelSet L q none) => d.val.val) he)).2)
  · rintro ⟨⟨⟨r,j⟩,hd⟩,ha⟩
    obtain ⟨_,he,hr,_⟩ := (Y.mem_labelSet_none L q hq _).mp ha
    change r = q at hr
    subst r
    exact ⟨⟨j,he⟩,rfl⟩

end CoefficientCase.Enlargement

namespace CoefficientCase.StableLevel.Sources

variable {R : StableLevel A p S} (L : R.Sources)

/-- The case chosen at a Levi position includes the actual lower family
when the datum is proper. -/
abbrev atPosition (z : R.Position) := (R.X.atLevi z.1).sourceCase (L.lowerAt z.1) z.2

structure ProductData (X : M.Resolved) (z : R.Position) where
  part : (L.atPosition z).ζ.Part (L.atPosition z).V
  identity : (L.atPosition z).ζ.IsUnipotentPart (L.atPosition z).V part
  member : L.atPosition z ∈ X.cases
  quasi : (L.atPosition z).G.toMultipleGroup.IsQuasiSplit
  rows : (R.X.atLevi z.1).Coverage
  transfer : (R.X.atLevi z.1).C.proper.Matches
  toral : ∀ i, ((R.X.atLevi z.1).C.proper.aux i).ToralImages

namespace ProductData

variable {L} {z : R.Position} (P : L.ProductData X z)

def block : X.StableBlock S :=
  ⟨L.atPosition z,P.part,⟨P.member,by rcases z with ⟨_,_|_⟩ <;> rfl,P.identity⟩,P.quasi⟩

def visible : Set P.block.Index :=
  (R.X.atLevi z.1).visibleIndices (L.lowerAt z.1) z.2 P.part

def matching : StableLeviLabel.Matching X (fun d : ↥P.visible => P.block.label d.val)
    (L.fibreLabel z) :=
  (R.X.atLevi z.1).visibleMatching (L.lowerAt z.1) (R.partAt z.1) z.2 P.part
    P.identity P.quasi X P.member (R.partAt_unipotent z.1) P.transfer P.toral
    P.rows.products P.rows.independent P.rows.spans P.identity P.quasi

end ProductData

structure Distinguished (X : M.Resolved) (i : WithTop R.L.Index) : Prop where
  member : (R.X.atLevi i).atLevel ∈ X.cases
  quasi : (R.X.atLevi i).atLevel.G.toMultipleGroup.IsQuasiSplit
  rows : (R.X.atLevi i).Coverage

namespace Distinguished

variable {i : WithTop R.L.Index} (P : Distinguished (R := R) X i)

def block (P : Distinguished (R := R) X i) : X.StableBlock S :=
  ⟨(R.X.atLevi i).atLevel,R.partAt i,⟨P.member,rfl,R.partAt_unipotent i⟩,P.quasi⟩

def matching (P : Distinguished (R := R) X i) :
    StableLeviLabel.Matching X P.block.label (L.fibreLabel ⟨i,none⟩) :=
  StableLeviLabel.Matching.of_eq X
    ((R.X.atLevi i).fullEquiv (L.lowerAt i) (R.partAt i) (R.partAt_unipotent i) P.rows P.quasi)
    (fun _ => P.member) (fun _ => rfl)

end Distinguished
end CoefficientCase.StableLevel.Sources

namespace CoefficientCase.IdentityAuxiliaries.Sources

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} (L : H.Sources R K)

open StableLevel.Sources

def FlagData (X : M.Resolved) : H.FlagPosition R K → Prop
  | .inl ⟨e,i⟩ => Distinguished (R := K e) X i
  | .inr i => Distinguished (R := R) X i ∧ A.G.toMultipleGroup.IsQuasiSplit

def flagBlock : ∀ z : H.FlagPosition R K, FlagData X z → X.StableBlock S
  | .inl ⟨_,_⟩, h => Distinguished.block h
  | .inr _, h => Distinguished.block h.1

def flagMatching (z : H.FlagPosition R K) (h : FlagData X z) :
    StableLeviLabel.Matching X (flagBlock z h).label (L.flagFibreLabel z) := by
  rcases z with ⟨e,i⟩ | i
  · exact Distinguished.matching (L.aux e) h
  · let P := Distinguished.matching L.base h.1
    let u : L.base.Fibre ⟨i,none⟩ ≃ L.FlagFibre (.inr i) :=
      { toFun := fun d => ⟨d,h.2⟩
        invFun := fun d => d.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨P.index.trans u,P.forward,P.backward⟩

end CoefficientCase.IdentityAuxiliaries.Sources

namespace CoefficientCase.IdentityAuxiliaries.OrbitPositions

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {D : H.OrbitPositions R K}
    {L : H.Sources R K}

/-- With a single copy in the orbit count, all multiplicity of stable
indices is retained inside the reference block. Only comparisons of the
full identity blocks and compatibility of detection are required. -/
def selectBlocks (D : H.OrbitPositions R K) (L : H.Sources R K) (X : M.Resolved)
    (one : ∀ b, Subsingleton (D.E.Label b)) (B : D.E.Class → X.StableBlock S)
    (P : ∀ z, L.base.ProductData X (D.levi z))
    (Q : ∀ z, Sources.FlagData X (D.group z))
    (u : ∀ z : D.E.LeviPositions, StableLeviLabel.Matching X (B z.1).label (P z).block.label)
    (v : ∀ z : D.E.GroupPositions, StableLeviLabel.Matching X (B z.1.1).label
      (Sources.flagBlock _ (Q z)).label)
    (keep : ∀ b, Set (B b).Index)
    (detected : ∀ (z : D.E.LeviPositions) (i : (B z.1).Index),
      i ∈ keep z.1 ↔ (u z).index i ∈ (P z).visible) :
    D.FibreSelection L X := by
  let e (b : D.E.Class) : (B b).Index × D.E.Label b ≃ (B b).Index :=
    { toFun := Prod.fst
      invFun := fun i => (i,D.E.label b)
      left_inv := fun a => Prod.ext rfl ((one b).elim _ _)
      right_inv := fun _ => rfl }
  let w (b : D.E.Class) : StableLeviLabel.Matching X
      (fun a : (B b).Index × D.E.Label b => (B b).label a.1) (B b).label :=
    StableLeviLabel.Matching.of_eq X (e b) (fun _ => (B b).atIdentity.member) (fun _ => rfl)
  refine ⟨fun b => (B b).Index,fun b a => (B b).label a.1,keep,
    fun b _ _ => .same (B b).atIdentity.member,?_,?_⟩
  · intro z
    exact (((w z.1).trans (u z)).restrict {a | a.1 ∈ keep z.1} (P z).visible
      (fun a => detected z a.1)).trans (P z).matching
  · intro z
    exact ((w z.1.1).trans (v z)).trans (L.flagMatching _ (Q z))

end CoefficientCase.IdentityAuxiliaries.OrbitPositions
end Langlands.Stabilization.Geometric
