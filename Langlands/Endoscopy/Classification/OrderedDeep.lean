import Langlands.Endoscopy.Classification.OrderedLifting
import Langlands.Representation.Jacquet.DeepTranslate

/-! # Compact averages for the ordered Jacquet character comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis Filter
open scoped Classical
universe u v w i g r o a

namespace LocalGroup.Cut
variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H)

/-- The character used in the normalized Jacquet action. -/
def weight : C.M →* ℂ :=
  letI := C.na
  letI := C.lc
  (Units.coeHom ℂ).comp
    (HaarModulus.closedInverseHalfCharacter C.U C.closedU C.M C.decomp.levi_le_normalizer)

abbrev Level (a : Subgroup.center C.M) (f : SchwartzBruhat C.M) :=
  Jacquet.DeepLevel C.M.subtype C.U C.weight a f

/-- Average in the acting subgroup and extend by zero to the packet group. -/
def deep {a : Subgroup.center C.M} {f : SchwartzBruhat C.M} (T : C.Level a f)
    (n : ℕ) : SchwartzBruhat L.X :=
  letI := C.na
  letI := C.lc
  letI := C.lcM
  letI := C.haarM
  SchwartzBruhat.extendZero H.isOpen (T.lift (measure L H) C.dm n)

end LocalGroup.Cut

namespace PacketTable.Transfers

/-- On each side the test is eventually given by compact averages at fixed levels.
The product decomposition and its levels can depend on the Levi test. -/
def OrderedCuts.TestLifts.CompactAverages
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} {Y : OrderedCuts D x s} {p : Y.P}
    (L : Y.TestLifts p) : Prop :=
  (∀ h, Y.Supported p h → ∃ T : (Y.ambient.cut p).Level L.b h,
    ∀ᶠ n in atTop, L.source n h = (Y.ambient.cut p).deep T n) ∧
  (∀ z (k : Y.PairTest (Y.rows.target p z)),
    let C := Y.pos.cut (Y.rows.target p z).1
    let E := Y.neg.cut (Y.rows.target p z).2
    ∃ (b : Subgroup.center C.M) (c : Subgroup.center E.M), (L.d z).val = (b.val, c.val) ∧
      ∃ (m : ℕ) (f : Fin m → SchwartzBruhat C.M) (h : Fin m → SchwartzBruhat E.M)
        (T : ∀ j, C.Level b (f j)) (U : ∀ j, E.Level c (h j)),
        k = ∑ j, SchwartzBruhat.tensor (f j) (h j) ∧
        ∀ᶠ n in atTop, L.target z n k = (L.χ z : ℂ) ^ n •
          ∑ j, SchwartzBruhat.tensor (C.deep (T j) n) (E.deep (U j) n))

/-- Specialize deep translation to one normalized cut and then to the ordered lifts. -/
def OrderedDeepStatement : Prop :=
  Jacquet.DeepTranslateStatement.{g,g,r,r} →
  (∀ {G : LocalGroup.{g}} {H : OpenSubgroup G.X} (C : LocalGroup.Cut G H)
    (π : G.Irr.{g,r}) (hπ : IsAdmissible (C.jacquet π).representation)
    {b : Subgroup.center C.M} {f : SchwartzBruhat C.M} (T : C.Level b f),
    ∀ᶠ n in atTop, G.theta π (C.deep T n) =
      C.leviTrace (C.jacquet π) hπ (GroupAction.leftTests (b.val ^ n) f)) ∧
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s) {p : Y.P}
    (L : Y.TestLifts p), L.CompactAverages → L.Character)

end PacketTable.Transfers
end Langlands.Endoscopy.Classification
