import Langlands.Stabilization.Geometric.RealizedTransfers
import Langlands.Stabilization.Ordinary.RealizedUnits

/-! # Continuing realized proper data and matching tests to more places -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Ordinary.ProjectedTransfer
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {Z : GlobalCentralTorus S.G}
    {ζ : Z.Character} {V W : Finset (Place F)} {T : GeometricTests ζ V} {U : GeometricTests ζ W}
    {D : DistributionBasis ζ V T} {E : DistributionBasis ζ W U}

/-- The principal exclusion depends only on the global class. -/
def ProperClass.enlarge (h : V ⊆ W) : ProperClass S V ↪ ProperClass S W where
  toFun c := ⟨Setting.EellOutside.enlarge h c.val,fun hq d hd he =>
    c.property hq d hd (he.trans (Setting.EellOutside.toEell_enlarge h c.val))⟩
  inj' _ _ he := Subtype.ext (Setting.EellOutside.enlarge_injective h (congrArg Subtype.val he))

namespace RealizedTransfer

variable {c : ProperClass S V} (A : RealizedTransfer D c)

/-- Keep all dual and local data of the representative at the enlarged level. -/
def enlargedRep (h : V ⊆ W) : S.RealizedRepresentative ((ProperClass.enlarge h c).val.toEell) :=
  { A.rep with class_eq := A.rep.class_eq.trans (Setting.EellOutside.toEell_enlarge h c.val).symm }

/-- The geometric spaces and their restriction maps at the larger finite
stage. No transfer relation on products of tests is included. -/
structure Level (E : DistributionBasis ζ W U) where
  tests : GeometricTests A.setup.targetCharacter W
  basis : DistributionBasis A.setup.targetCharacter W tests
  image : ↥basis.Δ → Option E.ΔE
  src : A.setup.source.At W →ₗ[ℂ] U.space
  tgt : A.setup.target.At W →ₗ[ℂ] tests.space
  rows : Set (Row A.data W)
  compatible : Compatible rows src (basis.stablyNull.mkQ.comp tgt)

namespace Level

variable {A} (B : A.Level E)

def entry (h : V ⊆ W) : RealizedTransfer E (ProperClass.enlarge h c) where
  rep := A.enlargedRep h
  setup := A.setup
  qs := A.qs
  data := A.data
  good := A.good.trans h
  tests := B.tests
  basis := B.basis
  image := B.image
  src := B.src
  tgt := B.tgt
  rows := B.rows
  compatible := B.compatible

theorem coefficient (h : V ⊆ W) : (B.entry h).rep.coefficient = A.rep.coefficient := rfl

variable [DecidableEq (Place F)] (P : GlobalCentralTorus.UnramifiedProduct D E)
    (Q : GlobalCentralTorus.UnramifiedProduct A.basis B.basis)
    (u : P.tests) (v : Q.tests)

/-- The restriction maps evaluate finite tensors on the height domains,
and the added tests are the products of the chosen local units. -/
structure Realizes : Prop where
  srcV : ∀ a, (A.src a).val = (LocalLabels.ofLevels A.setup.sourceLevels ζ).geometric
    (fun w => A.good (A.data.good.admissible.infinite_mem w)) Z a
  srcW : ∀ a, (B.src a).val = (LocalLabels.ofLevels A.setup.sourceLevels ζ).geometric
    (fun w => P.subset (A.good (A.data.good.admissible.infinite_mem w))) Z a
  tgtV : ∀ a, (A.tgt a).val = TargetLevels.geometric A.setup
    (fun w => A.good (A.data.good.admissible.infinite_mem w)) a
  tgtW : ∀ a, (B.tgt a).val = TargetLevels.geometric A.setup
    (fun w => P.subset (A.good (A.data.good.admissible.infinite_mem w))) a
  sourceUnit : u.val = (LocalLabels.ofLevels A.setup.sourceLevels ζ).units (W \ V)
  targetUnit : v.val = (LocalLabels.ofLevels A.setup.targetLevels A.setup.targetCharacter).units (W \ V)

variable {B P Q u v} (r : B.Realizes P Q u v)

include r in
theorem Realizes.source (a : A.setup.source.At V) :
    B.src (transition A.setup.source.unit (blocks_mono P.subset) a) = P.tensor (A.src a) u := by
  apply Subtype.ext
  rw [r.srcW,← enlarge_eq_tensor A.setup.sourceLevels ζ P (A.src a) u r.sourceUnit,r.srcV]
  exact geometric_transition _ _ P.subset (fun w => A.good (A.data.good.admissible.infinite_mem w))
    (fun p _ hn => (A.data.sourceGood p (fun hp => hn (A.good hp))).1) a

include r in
theorem Realizes.target (b : A.setup.target.At V) :
    B.tgt (transition A.setup.target.unit (blocks_mono P.subset) b) = Q.tensor (A.tgt b) v := by
  apply Subtype.ext
  rw [r.tgtW,← enlarge_eq_tensor A.setup.targetLevels A.setup.targetCharacter Q (A.tgt b) v
    r.targetUnit,r.tgtV]
  exact TargetLevels.geometric_transition A.setup P.subset
    (fun w => A.good (A.data.good.admissible.infinite_mem w))
    (fun p _ hn => (A.data.targetGood p (fun hp => hn (A.good hp))).1) b

include r in
/-- Pass the finite transfer theorem with its local fundamental lemma to
the geometric tests. Stable nullity is needed only for the one unit. -/
theorem Realizes.match_tensor (H : A.data.Hypotheses)
    (hn : ∀ g ∈ A.basis.stablyNull, Q.tensor g v ∈ B.basis.stablyNull)
    {f : T.space} {g : A.tests.space} (h : A.Match f g) :
    (B.entry P.subset).Match (P.tensor f u) (Q.tensor g v) := by
  obtain ⟨a,b,rfl,hab,hg⟩ := h
  refine ⟨_,_,r.source a,A.data.enlarge H A.good P.subset hab,?_⟩
  change Q.tensor g v - B.tgt (transition A.setup.target.unit (blocks_mono P.subset) b) ∈
    B.basis.stablyNull
  rw [r.target]
  have he := hn _ hg
  rw [map_sub,LinearMap.sub_apply] at he
  exact he

end Level
end RealizedTransfer
end Langlands.Stabilization.Geometric
