import Langlands.BaseChange.Unitary.SimilitudeLeviBlockTransport

/-! # Leading conjugators and the reference transport with a final multiplier -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

open Langlands.GeneralLinear Langlands.TraceFormula
open private isLeviStablyConjugate_iff_allBlocks from
  Langlands.BaseChange.Unitary.SimilitudeLeviProductFibres

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

open SimilitudeModel

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
    (hE : IsField E.base.M) (w : E.base.unitary.W) (B : BlockShape n)
    (P : StandardLeviShape E.base.unitary) (hP : ∀ v, P.blocks v = B)
    (hPL : ∀ v, (E.upperLeviShape P).blocks v = B)
    (hB : B.reverse = B) (m : E.base.standardLevi P) (hm : E.base.IsRegularSemisimple m.val)

local notation "PL" => E.upperLeviShape P
local notation "X" => E.base.leviBlocks B P hP
local notation "Y" => E.upper.leviBlocks B PL hPL

/-- The linear equations for an ordinary block frame. -/
def OrdinaryBlockFrame (y : E.base.standardLevi P) (z : B.Levi E.base.M) : Prop :=
  ∀ i, MulAut.conj (z i) ((X) m i) = (X) y i

/-- The linear equations for a block frame of the ordered norm. -/
def NormBlockFrame (y : E.upper.standardLevi PL) (z : B.Levi E.upper.M) : Prop :=
  ∀ i, MulAut.conj (z i) (E.linearBlockExtend (B.size i) ((X) m i)) =
    orderedNorm (E.linearBlockAction (B.size i)) E.degree ((Y) y i)

omit [NeZero n] in
theorem exists_ordinaryBlockFrame (y : E.base.standardLevi P)
    (hy : E.base.IsLeviStablyConjugate P m y) :
    ∃ z, E.OrdinaryBlockFrame B P hP m y z := by
  have h := ((isLeviStablyConjugate_iff_allBlocks E.base B P hP m y).mp hy).2
  choose z hz using fun i => isConj_iff.mp (h i)
  exact ⟨z, hz⟩

theorem exists_normBlockFrame (y : E.upper.standardLevi PL) (hy : E.IsLeviNormOf P m y) :
    ∃ z, E.NormBlockFrame B P hP hPL m y z := by
  choose z hz using ((E.isLeviNormOf_iff_linearBlocks B P hP hPL m y).mp hy).2
  exact ⟨z, hz⟩

omit [NeZero n] in
theorem leadingBaseMap_eq (x : ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.base.M)
    (z : B.Levi E.base.M) (a : E.LeadingReference hE w B x) (j : LeadingBlock B) :
    E.leadingBaseMap hE w B x (fun j => (z j.val)⁻¹) a j =
      MulAut.conj (z j.val) ((E.linearBlockBaseEquiv hE w (B.size j.val)).symm (a j).val) := by
  simp only [leadingBaseMap, inv_inv, MulAut.conj_apply]

omit [NeZero n] in
theorem leadingUpperMap_eq (x : ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.base.M)
    (z : B.Levi E.upper.M) (a : E.LeadingReference hE w B x) (j : LeadingBlock B) :
    E.leadingUpperMap hE w B x (fun j => z j.val) a j =
      MulAut.conj (z j.val) (E.linearBlockExtend (B.size j.val)
        ((E.linearBlockBaseEquiv hE w (B.size j.val)).symm (a j).val)) := by
  rw [← E.baseChange_linearBlockBaseEquiv hE w, ContinuousMulEquiv.apply_symm_apply]
  rfl

variable (hi : IsEmpty (MiddleBlock B))
local notation "D" => E.base.leviProductEquivMultiplier B P hP hB hi
local notation "U" => E.upper.leviProductEquivMultiplier B PL hPL hB hi
local notation "R" => E.multiplierReferenceEquiv hE w B P hP hB m hi hm
local notation "b₀" => fun j : LeadingBlock B => E.linearBlockBaseEquiv hE w (B.size j.val)

/-- Ordinary reference transport splits into leading conjugation and identity
on the multiplier. -/
theorem ordinaryMultiplier_transport {y : E.base.standardLevi P} (g : E.base.H)
    (hg : MulAut.conj g (E.base.matrixUnit m.val) = E.base.matrixUnit y.val)
    (hν : E.base.multiplier m.val = E.base.multiplier y.val) (z : B.Levi E.base.M)
    (hz : E.OrdinaryBlockFrame B P hP m y z)
    (a : E.LeadingReference hE w B ((D) m).1) (b : Fˣ) :
    (E.base.centralizerConj hm g hg hν ((R) (a,b))).val =
      ((D).symm (E.leadingBaseMap hE w B ((D) m).1 (fun j => (z j.val)⁻¹) a, b)).val := by
  let u := (D).symm ((fun j => ((b₀) j).symm (a j).val), b)
  have hu : ((R) (a,b)).val = u.val := rfl
  have hd : (D) u = ((fun j => ((b₀) j).symm (a j).val), b) := (D).apply_symm_apply _
  obtain ⟨v, hv, he⟩ := E.base.centralizerConj_hasLeviBlocks B P hP hm g hg hν z hz _ u hu
  rw [hv]
  apply congrArg Subtype.val
  apply (D).injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    refine Eq.trans ?_ (E.leadingBaseMap_eq hE w B ((D) m).1 z a j).symm
    have h := congrArg (fun p => p.1 j) hd
    exact (congrFun he j.val).trans (congrArg (MulAut.conj (z j.val)) h)
  · change E.base.multiplier v.val = b
    rw [← hv]
    exact congrArg Prod.snd hd

/-- Twisted reference transport splits into scalar extension followed by
leading conjugation, and scalar extension on the multiplier. -/
theorem twistedMultiplier_transport {y : E.upper.standardLevi PL} (g : E.upper.H)
    (hg : MulAut.conj g (E.upper.matrixUnit (E.baseChange m.val)) = E.upper.matrixUnit (E.norm y.val))
    (hν : E.base.multiplier m.val = E.scalarNorm (E.upper.multiplier y.val)) (z : B.Levi E.upper.M)
    (hz : E.NormBlockFrame B P hP hPL m y z)
    (a : E.LeadingReference hE w B ((D) m).1) (b : Fˣ) :
    (E.twistedCentralizerConj hm g hg hν ((R) (a,b))).val =
      ((U).symm (E.leadingUpperMap hE w B ((D) m).1 (fun j => z j.val) a,
        Units.map (algebraMap F E.extension.L).toMonoidHom b)).val := by
  let u := (D).symm ((fun j => ((b₀) j).symm (a j).val), b)
  have hu : ((R) (a,b)).val = u.val := rfl
  have hd : (D) u = ((fun j => ((b₀) j).symm (a j).val), b) := (D).apply_symm_apply _
  obtain ⟨v, hv, he⟩ := E.twistedCentralizerConj_hasLeviBlocks B P hP hPL hm g hg hν z hz _ u hu
  rw [hv]
  apply congrArg Subtype.val
  apply (U).injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    refine Eq.trans ?_ (E.leadingUpperMap_eq hE w B ((D) m).1 z a j).symm
    have h := congrArg (fun p => p.1 j) hd
    exact (congrFun he j.val).trans (congrArg (MulAut.conj (z j.val))
      (congrArg (E.linearBlockExtend (B.size j.val)) h))
  · change E.upper.multiplier v.val = _
    rw [← hv]
    exact congrArg (Units.map (algebraMap F E.extension.L).toMonoidHom) (congrArg Prod.snd hd)

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
