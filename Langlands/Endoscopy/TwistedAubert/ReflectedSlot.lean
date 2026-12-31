import Langlands.Endoscopy.TwistedAubert.RowRestriction
import Langlands.Endoscopy.TwistedGL.TwistedSubgroupsProof

/-! # The pinned action on one row of a stable Jacquet module -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Aubert.ActualCutComplex Aubert.General.GroupTransport
universe u v w
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {n : ℕ} {C : BlockShape n}
local notation "D" => E.canonicalTopologicalData
local instance slotTopology : TopologicalSpace E.Carrier := (D).topology
local instance slotTopRing : IsTopologicalRing E.Carrier :=
  NormalizedIntertwining.isTopologicalRing (D)
variable {K : Type w} [Field K] [Algebra K E.Carrier]
  (c : E.Carrier ≃ₐ[K] E.Carrier) (hc : c * c = 1) (hcont : Continuous c)

namespace RowRestriction

private theorem slot_at {k i : Fin C.length} (h : i = k) (e : C.size k = C.size i)
    (g : GeneralLinear (C.size k) E.Carrier) :
    slot E C k g i = changeRank E e g := by
  subst i
  exact Pi.mulSingle_eq_same _ _

/-- Insert the matrix in one coordinate of the Levi. Pinned pullback sends it to
the reflected coordinate and applies the pinned automorphism in the block. -/
theorem twist_slot {C' : BlockShape n} (he : C.reverse = C')
    (k : Fin C.length) (j : Fin C'.length) (hj : j.val = k.rev.val)
    (e : C.size k = C'.size j) (g : GeneralLinear (C.size k) E.Carrier) :
    glTwist c n hc (C.leviEmbedding E.Carrier (slot E C k g)) =
      C'.leviEmbedding E.Carrier (slot E C' j (glTwist c (C'.size j) hc (changeRank E e g))) := by
  subst C'
  have h : j = k.rev := Fin.ext hj
  subst j
  rw [TwistedGL.glTwist_leviEmbedding_field]
  apply congrArg (C.reverse.leviEmbedding E.Carrier)
  funext i
  by_cases hi : i = k.rev
  · subst i
    refine (congrArg (glTwist c (C.size k.rev.rev) hc) (slot_at (Fin.rev_rev k) e g)).trans ?_
    symm
    exact Pi.mulSingle_eq_same _ _
  · have hin : i.rev ≠ k := Fin.rev_ne_iff.mpr hi
    rw [show slot E C k g i.rev = 1 from Pi.mulSingle_eq_of_ne hin _, map_one]
    symm
    exact Pi.mulSingle_eq_of_ne hi _

/-- The isomorphism from the testing group of one row to the opposite row group. -/
def opposite (he : C.reverse = C) (k : Fin C.length) :
    GeneralLinear (C.size k) E.Carrier ≃ₜ* GeneralLinear (C.size k.rev) E.Carrier :=
  (changeRank E (RowOrbits.size_rev he k).symm).trans
    (glTwistContinuous c (C.size k.rev) hc hcont)

end RowRestriction

namespace GLComplex
open RowRestriction
variable (Y : GLComplex.{u,v} E.canonicalTopologicalData n) {s : Cuts n}

theorem stable_slot (hp : Y.θ.toMulEquiv = glTwist c n hc) (hs : reflect s = s)
    (he : (shape s).reverse = shape s) (k : Fin (shape s).length)
    (g : GeneralLinear ((shape s).size k) E.Carrier) (x : Y.leviRep s) :
    Y.stableValue hs ((Y.leviRep s).ρ (slot E (shape s) k g) x) =
      (Y.leviRep s).ρ (slot E (shape s) k.rev (opposite c hc hcont he k g))
        (Y.stableValue hs x) := by
  let A := Y.stableChange hs
  let m := slot E (shape s) k g
  let m' := slot E (shape s) k.rev (opposite c hc hcont he k g)
  have hm : subgroupEquiv Y.θ A.carries ((shape s).leviInParabolic E.Carrier m) =
      (shape s).leviInParabolic E.Carrier m' := by
    apply Subtype.ext
    change Y.θ.toMulEquiv ((shape s).leviEmbedding E.Carrier m) =
      (shape s).leviEmbedding E.Carrier m'
    rw [hp]
    exact twist_slot c hc he k k.rev rfl (RowOrbits.size_rev he k).symm g
  have h := A.intertwines ((shape s).leviInParabolic E.Carrier m) x
  change A.value ((Y.leviRep s).ρ ((shape s).leviProjection E.Carrier
    ((shape s).leviInParabolic E.Carrier m)) x) =
    (Y.leviRep s).ρ ((shape s).leviProjection E.Carrier
      (subgroupEquiv Y.θ A.carries ((shape s).leviInParabolic E.Carrier m))) (A.value x) at h
  rw [hm,BlockShape.leviProjection_section,BlockShape.leviProjection_section] at h
  exact h

end GLComplex
end Langlands.Endoscopy.TwistedAubert
