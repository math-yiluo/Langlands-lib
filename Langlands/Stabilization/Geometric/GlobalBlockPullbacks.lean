import Langlands.Stabilization.Geometric.UnipotentOriginalTests

/-! # Pullbacks to a common stable block at two levels -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {R : M.Resolved}

namespace CoefficientSystem.Resolved.StableBlock

/-- The setting fixes the coefficient system member, and the unipotent
part is unique in that setting. -/
theorem eq_of_setting {U B : R.StableBlock W} (h : U.B.setting = B.B.setting) : U = B := by
  rcases U with ⟨A,p,ha,_⟩
  rcases B with ⟨B,q,hb,_⟩
  obtain rfl := R.eq_of_setting ha.member hb.member h
  obtain rfl := ha.identity.unique hb.identity
  rfl

variable [DecidableEq (Place F)]

/-- An original-level presentation for every label in the block. -/
structure Presentations (U : R.StableBlock W) (V : Finset (Place F)) where
  data : U.Index → StableLeviLabel.Presentation V W
  label : ∀ i, (data i).label = U.label i

variable {U B D : R.StableBlock W}

/-- The change on the enlarged block specifies the target of each tensor change. -/
structure Pullback (A : U.Presentations V) (T : D.Presentations V) where
  change : U.Change D
  tensor : ∀ i, (A.data i).TensorChange (T.data (change.matching.index i))

structure Common (A : U.Presentations V) (E : B.Presentations V) where
  block : R.StableBlock W
  target : block.Presentations V
  left : Pullback A target
  right : Pullback E target

namespace Common

variable {A : U.Presentations V} {E : B.Presentations V} (C : Common A E)

def change : U.Change B := C.left.change.trans C.right.change.symm

theorem index (i : U.Index) :
    C.right.change.matching.index (C.change.matching.index i) = C.left.change.matching.index i :=
  C.right.change.matching.index.apply_symm_apply _

def Visible (s : Set U.Index) (t : Set B.Index) : Prop :=
  ∃ r, C.left.change.Respects s r ∧ C.right.change.Respects t r

theorem visible_all : C.Visible Set.univ Set.univ :=
  ⟨Set.univ,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

theorem respects {s : Set U.Index} {t : Set B.Index} (h : C.Visible s t) :
    C.change.Respects s t := by
  obtain ⟨r,hl,hr⟩ := h
  exact hl.trans hr.symm

variable (i : U.Index) (s : (U.label i).OriginalTest V)
    (t : (B.label (C.change.matching.index i)).OriginalTest V)

def pullLeft (h : s.data = A.data i) :
    s.data.TensorChange (C.target.data (C.left.change.matching.index i)) :=
  h.symm ▸ C.left.tensor i

def pullRight (h : t.data = E.data (C.change.matching.index i)) :
    t.data.TensorChange (C.target.data (C.left.change.matching.index i)) := by
  rw [h,← C.index i]
  exact C.right.tensor _

/-- Test agreement on the original group of the common presentation
suffices at the very index selected by the enlarged change. -/
theorem agree (hs : s.data = A.data i) (ht : t.data = E.data (C.change.matching.index i))
    (hn : (C.pullRight i t ht).old.test t.test - (C.pullLeft i s hs).old.test s.test ∈
      (C.target.data (C.left.change.matching.index i)).D.stablyNull) : t.Agree s :=
  ⟨_,C.pullRight i t ht,C.pullLeft i s hs,hn⟩

end Common
end CoefficientSystem.Resolved.StableBlock

namespace Descent.EllipticTransport

open GeometricRange GlobalCentralTorus.UnramifiedProduct.Indexed
open CoefficientSystem.Resolved.StableBlock

variable [DecidableEq (Place F)]
    {G H : GlobalKGroup F} {Z : GlobalCentralTorus G} {Y : GlobalCentralTorus H}
    {ζ : Z.Character} {ξ : Y.Character} {T : GeometricTests ζ V} {U : GeometricTests ξ V}
    {T' : GeometricTests ζ W} {U' : GeometricTests ξ W}
    {D : DistributionBasis ζ V T} {E : DistributionBasis ξ V U}
    {D' : DistributionBasis ζ W T'} {E' : DistributionBasis ξ W U'}
    (P : EllipticTransport M D E) (Q : EllipticTransport M D' E')
    {L : GlobalCentralTorus.UnramifiedProduct D D'} {K : GlobalCentralTorus.UnramifiedProduct E E'}
    (I : L.Indexed) (J : K.Indexed)

/-- Pullbacks at the old places, the enlarged places and the complement,
with the enlarged invariant form comparison on admissible tests. -/
structure TensorData (R : M.Resolved) where
  q : GlobalCentralExtension H G
  old : P.basis.PullsTests q
  large : Q.basis.PullsTests q
  invariant : ∀ f ∈ T'.adm, (Q.left R.b).invariantForm elliptic f =
    (Q.right R.b).invariantForm elliptic (Q.basis.test f)
  rows : (I.withCoefficients (P.left R.b) (Q.left R.b)).Coverage
  stable : (I.withCoefficients (P.left R.b) (Q.left R.b)).StableTensor
  rows' : (J.withCoefficients (P.right R.b) (Q.right R.b)).Coverage
  stable' : (J.withCoefficients (P.right R.b) (Q.right R.b)).StableTensor
  extra : ∀ g : L.tests, (fun x : H.Points (W \ V) =>
    g.val ⟨q.indicesAt _ x.1,q.pointsAt _ x.1 x.2⟩) ∈ K.tests

namespace TensorData

variable {P Q I J} (Z : TensorData P Q I J R)
    (A : R.RawFamilies) (hl : UnipotentRawLiftsStatement.{0,0,0,0,0})
    (hc : ConjugacyMeasureStatement.{0})
    (hu : G.toMultipleGroup.IsQuasiSplit) (p : ζ.Part W) (h : ζ.IsUnipotentPart W p)

def source : (Q.sourceBlock R hu p h).Presentations V where
  data := (I.withCoefficients (P.left R.b) (Q.left R.b)).present Z.rows Z.stable hu h
  label _ := rfl

def target : (Q.targetBlock R hu p
    ((Q.measuredKernels R A hl hc Z.large).identity Q.weyl Q.variation h)).Presentations V where
  data := (J.withCoefficients (P.right R.b) (Q.right R.b)).present Z.rows' Z.stable' (Q.quasi.mp hu)
    ((Q.measuredKernels R A hl hc Z.large).identity Q.weyl Q.variation h)
  label _ := rfl

def pullback : Pullback (Z.source hu p h) (Z.target A hl hc hu p h) where
  change := Q.measuredChange R A hl hc Z.large Z.invariant hu p h
  tensor := measuredTensorChange R P Q I J A hl hc Z.old Z.large Z.invariant
    Z.rows Z.stable Z.rows' Z.stable' Z.extra hu p h

section Proper

variable {a : AuxiliaryTransfer D'} {b : AuxiliaryTransfer E'}
    {Ta : GeometricTests a.character V} {Tb : GeometricTests b.character V}
    {Da : DistributionBasis a.character V Ta} {Db : DistributionBasis b.character V Tb}
    {S : EllipticTransport M Da Db} {B : EllipticTransport M a.basis b.basis}
    {L₁ : GlobalCentralTorus.UnramifiedProduct Da a.basis}
    {K₁ : GlobalCentralTorus.UnramifiedProduct Db b.basis}
    {I₁ : L₁.Indexed} {J₁ : K₁.Indexed}

/-- Intertwining at the enlarged level detects the same stable indices
on either side of the pullback, including the indices with zero image. -/
theorem visible (Z : TensorData S B I₁ J₁ R)
    (p : a.character.Part W) (hp : a.character.IsUnipotentPart W p)
    (N : BasisTransport D' E') (hw : ζ.WeylConstant W) (hv : D'.LocalVariation elliptic)
    (ha : a.HasTransfer ∧ a.MatchesBasis) (hb : b.HasTransfer ∧ b.MatchesBasis)
    (ta : a.ToralImages) (tb : b.ToralImages) (hm : a.Intertwines b N B.basis)
    {r : ζ.Part W} (hr : ζ.IsUnipotentPart W r) (hr' : ξ.IsUnipotentPart W (N.part r)) :
    (Z.pullback A hl hc a.quasiSplit p hp).change.Respects
      {i | a.Visible ⟨⟨p,i.val⟩,i.property.2⟩}
      {i | b.Visible ⟨⟨B.basis.part p,i.val⟩,i.property.2⟩} :=
  B.measuredChange_visible R A hl hc Z.large Z.invariant p hp N hw hv ha hb ta tb hm hr hr'

end Proper
end TensorData
end Descent.EllipticTransport
end Langlands.Stabilization.Geometric
