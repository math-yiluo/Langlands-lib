import Langlands.Stabilization.Geometric.StableLeviComposition
import Langlands.Stabilization.Geometric.UnipotentMeasuredTransport

/-! # Matching stable labels through common auxiliary choices -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F}

namespace StableLeviLabel

variable {I J K : Type} {R : M.Resolved}
    {a : I → StableLeviLabel.{0,0,0,0} F S} {b : J → StableLeviLabel.{0,0,0,0} F S}
    {c : K → StableLeviLabel.{0,0,0,0} F S}

/-- An equivalence of occurrences with recursive comparisons in both
directions for every matched pair. -/
structure Matching (R : M.Resolved) (a : I → StableLeviLabel.{0,0,0,0} F S)
    (b : J → StableLeviLabel.{0,0,0,0} F S) where
  index : I ≃ J
  forward : ∀ i, Related R (a i) (b (index i))
  backward : ∀ i, Related R (b (index i)) (a i)

namespace Matching

def symm (P : Matching R a b) : Matching R b a where
  index := P.index.symm
  forward j := by simpa using P.backward (P.index.symm j)
  backward j := by simpa using P.forward (P.index.symm j)

def trans (P : Matching R a b) (Q : Matching R b c) : Matching R a c where
  index := P.index.trans Q.index
  forward i := (P.forward i).trans (Q.forward (P.index i))
  backward i := (Q.backward (P.index i)).trans (P.backward i)

def restrict (P : Matching R a b) (s : Set I) (t : Set J) (h : ∀ i, i ∈ s ↔ P.index i ∈ t) :
    Matching R (fun i : ↥s => a i.val) (fun j : ↥t => b j.val) where
  index := P.index.subtypeEquiv h
  forward i := P.forward i.val
  backward i := P.backward i.val

def of_eq (R : M.Resolved) (e : I ≃ J) (ha : ∀ i, (a i).B ∈ R.cases)
    (h : ∀ i, a i = b (e i)) : Matching R a b where
  index := e
  forward i := by rw [← h]; exact .same (ha i)
  backward i := by rw [← h]; exact .same (ha i)

end Matching

end StableLeviLabel

namespace CoefficientCase

variable (B : CoefficientCase.{0,0,0,0} F)

abbrev StableIndices (p : B.ζ.Part B.V) :=
  {j : B.D.delta p // (⟨p,j⟩ : B.D.ΔE) ∈ B.C.Δell}

/-- The whole stable elliptic family at the identity, before testing
the image and its factorization over the chosen places. -/
def identityLabel (h : B.V = S) (hq : B.G.toMultipleGroup.IsQuasiSplit)
    (p : B.ζ.Part B.V) (hp : B.ζ.IsUnipotentPart B.V p) (d : B.StableIndices p) :
    StableLeviLabel.{0,0,0,0} F S where
  B := B
  places := h
  quasi := hq
  δ := ⟨⟨p,d.val⟩,d.property.2⟩
  elliptic := d.property
  admissible := B.D.admissibleΔE_of_identity _ hp

end CoefficientCase

namespace Descent.EllipticTransport

variable {G H : GlobalKGroup F} {Z : GlobalCentralTorus G} {Y : GlobalCentralTorus H}
    {ζ : Z.Character} {ξ : Y.Character} {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
    (X : EllipticTransport M D E) (R : M.Resolved)
    (hI : ∀ f ∈ T.adm, (X.left R.b).invariantForm elliptic f =
      (X.right R.b).invariantForm elliptic (X.basis.test f))

include hI in
theorem Selection.reverse_related (P : X.Selection R) :
    StableLeviLabel.Related R P.target P.source := by
  refine StableLeviLabel.related_reverse (R := R) ⟨X.sourceIndex,rfl⟩ ⟨X.targetIndex,rfl⟩
    (P.change hI) (P.auxiliaries hI) (fun f => ⟨X.basis.test f,rfl,rfl⟩) ?_
  intro a ha
  let e := a.val.1.1
  let d := a.val.1.2
  apply StableLeviLabel.eq_of_coordinate R
    (R.auxiliary_mem ⟨X.sourceIndex,rfl⟩ e)
    (R.auxiliary_mem ⟨X.targetIndex,rfl⟩ (X.proper.index e))
  exact Sigma.ext (congrArg Subtype.val (X.proper.common e))
    (ProperTransport.sameLabel_properties R (X.proper.common e) d).2.2

/-- Match all the labels over the identity parts. The two proper
systems use common children and the invariant forms agree on
admissible tests. -/
def matchIdentity (A : R.RawFamilies) (hl : UnipotentRawLiftsStatement.{0,0,0,0,0})
    (hc : ConjugacyMeasureStatement.{0}) {q : GlobalCentralExtension H G}
    (h : X.basis.PullsTests q)
    (hI : ∀ f ∈ T.adm, (X.left R.b).invariantForm elliptic f =
      (X.right R.b).invariantForm elliptic (X.basis.test f))
    (hq : G.toMultipleGroup.IsQuasiSplit) (p : ζ.Part S) (hp : ζ.IsUnipotentPart S p) :
    StableLeviLabel.Matching R
      ((M.problem X.sourceIndex (R.b X.sourceIndex)).identityLabel (S := S) rfl hq p hp)
      ((M.problem X.targetIndex (R.b X.targetIndex)).identityLabel rfl (X.quasi.mp hq)
        (X.basis.part p) ((X.measuredKernels R A hl hc h).identity X.weyl X.variation hp)) := by
  let e := X.measuredFibre R A hl hc h p hp
  let pick (d : {j : D.delta p // (⟨p,j⟩ : D.ΔE) ∈ (X.left R.b).Δell}) : X.Selection R :=
    { quasi := hq
      d := ⟨⟨p,d.val⟩,d.property.2⟩
      srcEll := d.property
      srcAdm := D.admissibleΔE_of_identity _ hp
      tgtEll := (e d).property
      tgtAdm := E.admissibleΔE_of_identity _
        ((X.measuredKernels R A hl hc h).identity X.weyl X.variation hp) }
  exact ⟨e, fun d => (pick d).related hI, fun d => Selection.reverse_related X R hI (pick d)⟩

end Descent.EllipticTransport

end Langlands.Stabilization.Geometric
