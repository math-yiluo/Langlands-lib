import Langlands.Stabilization.Geometric.UnipotentImageTransport
import Langlands.Stabilization.Geometric.UnipotentSystemFlags

/-! Stable Levi labels under a comparison of elliptic forms. -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {G H : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {Y : GlobalCentralTorus H}
    {ζ : Z.Character} {ξ : Y.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
    {M : CoefficientSystem.{0,0,0,0} F}

theorem StableLeviLabel.eq_of_coordinate (R : M.Resolved)
    {a b : StableLeviLabel.{0,0,0,0} F S} (ha : a.B ∈ R.cases) (hb : b.B ∈ R.cases)
    (he : a.coordinate = b.coordinate) : a = b := by
  have h := R.eq_of_setting ha hb (Sigma.mk.inj he).1
  obtain ⟨A,hA,q,d,l,r⟩ := a
  obtain ⟨B,hB,q',d',l',r'⟩ := b
  change A = B at h
  subst B
  have hd : d = d' := Subtype.ext (eq_of_heq (Sigma.mk.inj he).2)
  subst d'
  rfl

namespace Descent

namespace ProperTransport

variable {i j : ↥M.settings}

theorem sameLabel_properties (R : M.Resolved) (h : i = j) (d : ↥i.val.D.Δ) :
    (d.val ∈ (M.families i (R.b i)).Δell ↔
      (sameLabel (M := M) h d).val ∈ (M.families j (R.b j)).Δell) ∧
    (i.val.D.admissibleΔE d.val ↔ j.val.D.admissibleΔE (sameLabel (M := M) h d).val) ∧
    HEq d.val (sameLabel (M := M) h d).val := by
  subst j
  exact ⟨Iff.rfl,Iff.rfl,HEq.rfl⟩

end ProperTransport

namespace EllipticTransport

variable (X : EllipticTransport M D E) (R : M.Resolved)

/-- One stable label whose image under the change of basis is also an
admissible elliptic label. -/
structure Selection where
  quasi : G.toMultipleGroup.IsQuasiSplit
  d : ↥D.Δ
  srcEll : d.val ∈ (X.left R.b).Δell
  srcAdm : D.admissibleΔE d.val
  tgtEll : X.basis.endoscopic d.val ∈ (X.right R.b).Δell
  tgtAdm : E.admissibleΔE (X.basis.endoscopic d.val)

namespace Selection

variable {X R} (P : X.Selection R)

def source : StableLeviLabel.{0,0,0,0} F S where
  B := M.problem X.sourceIndex (R.b X.sourceIndex)
  places := rfl
  quasi := P.quasi
  δ := P.d
  elliptic := P.srcEll
  admissible := P.srcAdm

def target : StableLeviLabel.{0,0,0,0} F S where
  B := M.problem X.targetIndex (R.b X.targetIndex)
  places := rfl
  quasi := X.quasi.mp P.quasi
  δ := ⟨X.basis.endoscopic P.d.val,(X.basis.stable_iff _).mpr P.d.property⟩
  elliptic := P.tgtEll
  admissible := P.tgtAdm

theorem allowed : elliptic.allowed P.d.val.1 :=
  (((localization D).2.2 X.weyl).2.1 P.d.val).mp P.srcAdm

variable (hI : ∀ f ∈ T.adm, (X.left R.b).invariantForm elliptic f =
    (X.right R.b).invariantForm elliptic (X.basis.test f))

/-- Use the test isomorphism with scale one. Localization of the
invariant form gives the required elliptic identity on the entire block. -/
def change : P.source.TestChange P.target where
  matchTest f g k := g = X.basis.test f ∧ k = 1
  total g := ⟨X.basis.test.symm g,1,(X.basis.test.apply_symm_apply g).symm,rfl⟩
  ordinary := X.basis.gamma P.d.val.1
  extended := X.basis.delta P.d.val.1
  selected := rfl
  orbital f g k h i := by
    obtain ⟨rfl,rfl⟩ := h
    rw [one_mul]
    exact (X.basis.ordinary P.d.val.1 i f).symm
  endoscopic f g k h i := by
    obtain ⟨rfl,rfl⟩ := h
    rw [one_mul]
    exact (X.basis.extended P.d.val.1 i f).symm
  elliptic f g k h := by
    obtain ⟨rfl,rfl⟩ := h
    rw [one_mul]
    change ((X.left R.b).invariantBlocks elliptic P.d.val.1).val f = _
    rw [X.invariant_eq R.solves hI _ P.allowed]
    exact X.basis.evaluate _ _ _

def pairs : P.source.B.C.proper.Pair ≃ P.target.B.C.proper.Pair :=
  Equiv.sigmaCongr X.proper.index X.label

def auxiliaries : (P.change hI).Auxiliaries where
  index := P.pairs
  image a j := X.image_iff a.1 a.2 _ P.allowed j
  elliptic a := by
    have h := ProperTransport.sameLabel_properties R (X.proper.common a.1) a.2
    exact ((R.solves X.sourceIndex a.1 a.2).1.trans h.1).trans
      (R.solves X.targetIndex (X.proper.index a.1) (X.label a.1 a.2)).1.symm
  admissible a := (ProperTransport.sameLabel_properties R (X.proper.common a.1) a.2).2.1
  weight a := X.proper.weight a.1

include hI in
theorem related : StableLeviLabel.Related R P.source P.target := by
  refine .paired ⟨X.sourceIndex,rfl⟩ ⟨X.targetIndex,rfl⟩ (P.change hI) (P.auxiliaries hI) ?_
  intro a ha
  let e := a.val.1.1
  let d := a.val.1.2
  refine StableLeviLabel.related_of_setting R
    (R.auxiliary_mem ⟨X.sourceIndex,rfl⟩ e)
    (R.auxiliary_mem ⟨X.targetIndex,rfl⟩ (X.proper.index e)) ?_ ?_
  · exact congrArg Subtype.val (X.proper.common e)
  · exact (ProperTransport.sameLabel_properties R (X.proper.common e) d).2.2

include hI in
theorem related_of_coordinates {a b : StableLeviLabel.{0,0,0,0} F S}
    (ha : a.B ∈ R.cases) (hb : b.B ∈ R.cases)
    (h : a.coordinate = P.source.coordinate) (k : b.coordinate = P.target.coordinate) :
    StableLeviLabel.Related R a b := by
  have he := StableLeviLabel.eq_of_coordinate R ha
    (b := P.source) ⟨X.sourceIndex,rfl⟩ h
  have hf := StableLeviLabel.eq_of_coordinate R hb
    (b := P.target) ⟨X.targetIndex,rfl⟩ k
  rw [he,hf]
  exact P.related hI

end Selection
end EllipticTransport
end Descent
end Langlands.Stabilization.Geometric
