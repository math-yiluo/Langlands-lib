import Langlands.Endoscopy.ECR.WeilCatalog

/-! # The co-tempered packet calculation with Weil realizations of the summands -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Langlands.Endoscopy.Parameter LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Langlands.FiniteRepresentation
open scoped Classical
universe u v w i l g r o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {P : Parameter.{u,v,w,i} C} {S : Spectrum.{u,v,w,g,r} C}

/-- Tensor presentations for the blocks occurring in one parameter, with invariant
pairings on the good first factors and dual equivalences for the other pairs. -/
structure WeilDecomposition (R : WeilCatalog C s) (P : Parameter.{u,v,w,i} C) where
  good : ∀ j, WeilArthurBlock F E ⟨_,C.lPos (P.block j)⟩ ⟨_,C.arthurPos (P.block j)⟩
  realizes : ∀ j, R.realize (P.block j) = aClassOf (good j).A
  pairing : ∀ j, ∃ B, IsInvariantPairing s.weilData (wdWeil (artinNorm F E) (good j).φ) B
  paired : ∀ b ∈ P.bad, ∃ (m m' n : ℕ+) (X : WeilArthurBlock F E m n) (Y : WeilArthurBlock F E m' n),
    (⟨_,R.realize b⟩ : SizedArthur F E) = ⟨_,aClassOf X.A⟩ ∧
    (⟨_,R.realize (C.dualConj b)⟩ : SizedArthur F E) = ⟨_,aClassOf Y.A⟩ ∧
    Nonempty (FiniteRepresentation.Equiv Y.weil.val (dual (restrict s.action.toMonoidHom X.weil.val)))

namespace WeilDecomposition
variable (D : WeilDecomposition R P)

theorem fixed (j : P.I) : s.conjugateDual (D.good j).base = (D.good j).base := by
  obtain ⟨_,h⟩ := D.pairing j
  exact (D.good j).base_selfDual s h

/-- The weights attached to the good occurrences, in the actual catalog dimensions. -/
def weights (j : P.I) : WeightString s.conjugateDual (C.arthurDim (P.block j)) :=
  s.weilWeightString (D.good j).base (D.fixed j) _

theorem classes_good (j : P.I) : R.classes (P.block j) = (D.weights j).classes := by
  rw [WeilCatalog.classes, D.realizes]
  exact (D.good j).weights_selfDual s (D.fixed j)

theorem iso (j k : P.I) (h : P.family.iso.r j k) : (D.weights j).classes = (D.weights k).classes := by
  rw [← D.classes_good, ← D.classes_good]
  exact congrArg R.classes h

include D in
theorem classes_paired (b : C.Block) (hb : b ∈ P.bad) :
    R.classes (C.dualConj b) = (R.classes b).map s.conjugateDual := by
  obtain ⟨_,_,_,X,Y,hX,hY,⟨e⟩⟩ := D.paired b hb
  let f (A : SizedArthur F E) := infinitesimalClasses A.2
  change f ⟨_,R.realize (C.dualConj b)⟩ = (f ⟨_,R.realize b⟩).map s.conjugateDual
  rw [hX, hY]
  exact X.weights_dual s Y (X.base_dual s Y e)

end WeilDecomposition

/-- The representation-theoretic inputs to the packet calculation for a specified
Weil decomposition. The old packet is expressed on the same component presentation. -/
structure WeilAubert (R : WeilCatalog C s) (S : Spectrum.{u,v,w,g,r} C) (P : Parameter.{u,v,w,i} C) where
  blocks : WeilDecomposition R P
  old : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P
  dual : S.Irr P.group → S.Irr P.group
  sign : S.Irr P.group → ℂ
  pairing : ∀ j, old.pairing j (P.family.centralRelations.mkQ P.sArthur) =
    R.sign P.blocks * sign (old.label j)
  virtual : A P.I → S.Irr P.group → S.Test P.group → ℂ
  character : ∀ x j f, S.Support P x f →
    virtual x (old.label j) f = sign (old.label j) * S.theta P.group (dual (old.label j)) f

namespace WeilAubert
variable (B : WeilAubert R S P)

/-- Specialize the packet construction to the calculated weights and pair sign. -/
def data : AubertData S P where
  Class := IrreducibleBasis.{l,0} (weilSubgroup F E)
  D := s.conjugateDual
  invol := s.conjugateDual_involutive
  weights := B.blocks.weights
  iso := B.blocks.iso
  old := B.old
  dual := B.dual
  beta := R.sign P.blocks
  sign := B.sign
  pairing := B.pairing
  virtual := B.virtual
  character := B.character

theorem sign_split {x : A P.I} (T : P.Split x) :
    B.data.correction x * R.sign P.blocks =
      R.sign T.pos.param.blocks * R.sign T.neg.param.blocks := by
  rw [R.sign_factor T.pos, R.sign_factor T.neg]
  exact B.data.correction_mul_blockSign R.classes B.blocks.classes_good B.blocks.classes_paired x

theorem generator (hpar : ∀ j k, (B.blocks.good j).base = (B.blocks.good k).base →
      (Even (C.arthurDim (P.block j)) ↔ Even (C.arthurDim (P.block k)))) (j : P.I) :
    B.data.correction (e j) = if Even (C.arthurDim (P.block j)) then 1 else
      -(-1 : ℂ) ^ (Finset.univ.filter fun k => (B.blocks.good k).base = (B.blocks.good j).base).card := by
  convert P.family.overlapCharacter_generator B.blocks.weights B.blocks.iso s.conjugateDual_involutive
    (fun k => (B.blocks.good k).base) B.blocks.fixed
    (fun k => s.weilWeightString_middle _ (B.blocks.fixed k) _) hpar j using 1
  all_goals congr!

theorem ecr2 {x : A P.I} (H : Endoscopic S P x)
    (U : WeilAubert R S H.split.pos.param) (V : WeilAubert R S H.split.neg.param)
    (hpos : H.posPacket = U.data.packet) (hneg : H.negPacket = V.data.packet)
    (transfer : ∀ f, S.Support P x f → ∀ h, H.Matches f h →
      B.data.aubertSum x f = U.data.aubertSum 0 h.1.val * V.data.aubertSum 0 h.2.val) :
    ECR2Statement B.data.packet H :=
  B.data.ecr2 H U.data V.data hpos hneg (B.sign_split H.split) transfer

end WeilAubert
end Langlands.Endoscopy.ECR
