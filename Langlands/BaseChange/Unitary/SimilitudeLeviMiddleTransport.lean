import Langlands.BaseChange.Unitary.SimilitudeLeviMultiplierTransport

/-! # Transport of a regular reference with a middle similitude group -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

open Langlands.GeneralLinear Langlands.TraceFormula
open private matrixUnitCoordinates from Langlands.BaseChange.Unitary.SimilitudeLeviProductCoordinates

namespace Langlands.BaseChange.Unitary
namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- A conjugator of the two linear matrices in coefficient coordinates. -/
def LinearFrame (x y : C.G) (z : GeneralLinear n C.M) : Prop :=
  MulAut.conj z (C.linearMatrix x) = C.linearMatrix y

theorem LinearFrame.transport {x y t u : C.G} {z : GeneralLinear n C.M}
    (hz : C.LinearFrame x y z) (hx : C.IsRegularSemisimple x) {g : C.H}
    (hg : MulAut.conj g (C.matrixUnit x) = C.matrixUnit y)
    (ht : Commute (C.matrixUnit t) (C.matrixUnit x))
    (hu : C.matrixUnit u = MulAut.conj g (C.matrixUnit t)) :
    C.linearMatrix u = MulAut.conj z (C.linearMatrix t) := by
  let e := matrixUnitCoordinates C
  have he (v : C.G) : e (MulAut.conj (e.symm z) (C.matrixUnit v)) =
      MulAut.conj z (C.linearMatrix v) := by
    simp only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]
    rfl
  have h : MulAut.conj g (C.matrixUnit x) = MulAut.conj (e.symm z) (C.matrixUnit x) := by
    apply e.injective
    rw [hg, he]
    exact Eq.symm hz
  change e (C.matrixUnit u) = _
  rw [hu, C.conj_eq_on_regular hx h ht, he]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem linearMatrix_injective_of_neZero : Function.Injective C.linearMatrix := by
  intro x y h
  exact C.matrixUnit_injective ((matrixUnitCoordinates C).injective h)

end SimilitudeModel
namespace UnramifiedSimilitudeDatum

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

variable (i : MiddleBlock B) [NeZero (B.size i.val)]
local notation "D" => E.base.leviProductEquivMiddle B P hP hB i
local notation "U" => E.upper.leviProductEquivMiddle B PL hPL hB i
local notation "R" => E.middleReferenceEquiv hE w B P hP hB m i hm
local notation "b₀" => fun j : LeadingBlock B => E.linearBlockBaseEquiv hE w (B.size j.val)
local notation "J" => E.antidiagonalRank (B.size i.val)
local notation "A" => (J).base
local notation "T" => (J).upper

omit [NeZero (B.size i.val)] [NeZero n] in
theorem middle_linearMatrix (x : E.base.standardLevi P) :
    (A).linearMatrix ((D) x).2 = (X) x i.val :=
  E.base.linearMatrix_leviMiddleProjection B P hP hB i x

omit [NeZero (B.size i.val)] [NeZero n] in
theorem upperMiddle_linearMatrix (x : E.upper.standardLevi PL) :
    (T).linearMatrix ((U) x).2 = (Y) x i.val :=
  E.upper.linearMatrix_leviMiddleProjection B PL hPL hB i x

omit [NeZero n] in
theorem normMiddle_linearMatrix (x : E.upper.standardLevi PL) :
    (T).linearMatrix ((J).norm ((U) x).2) =
      orderedNorm (E.linearBlockAction (B.size i.val)) E.degree ((Y) x i.val) := by
  change (T).linearMatrix (orderedNorm (J).action E.degree ((U) x).2) = _
  rw [orderedNorm_hom (T).linearMatrix (J).action (E.linearBlockAction (B.size i.val))
    (fun _ => rfl)]
  exact congrArg (orderedNorm (E.linearBlockAction (B.size i.val)) E.degree)
    (E.upperMiddle_linearMatrix B P hPL hB i x)

omit [NeZero n] [NeZero (B.size i.val)] in
theorem middle_extended_linearMatrix (x : E.base.standardLevi P) :
    (T).linearMatrix ((J).baseChange ((D) x).2) =
      E.linearBlockExtend (B.size i.val) ((X) x i.val) :=
  congrArg (E.linearBlockExtend (B.size i.val)) (E.middle_linearMatrix B P hP hB i x)

/-- The ordinary transport respects product coordinates for any frame in the
middle similitude group. -/
theorem ordinaryMiddle_transport {y : E.base.standardLevi P} (g : E.base.H)
    (hg : MulAut.conj g (E.base.matrixUnit m.val) = E.base.matrixUnit y.val)
    (hν : E.base.multiplier m.val = E.base.multiplier y.val) (z : B.Levi E.base.M)
    (hz : E.OrdinaryBlockFrame B P hP m y z)
    (hr : (A).IsRegularSemisimple ((D) m).2) (k : (A).H)
    (hk : MulAut.conj k ((A).matrixUnit ((D) m).2) = (A).matrixUnit ((D) y).2)
    (hs : (A).multiplier ((D) m).2 = (A).multiplier ((D) y).2)
    (a : E.LeadingReference hE w B ((D) m).1) (b : (A).centralizer ((D) m).2) :
    (E.base.centralizerConj hm g hg hν ((R) (a,b))).val =
      ((D).symm (E.leadingBaseMap hE w B ((D) m).1 (fun j => (z j.val)⁻¹) a,
        ((A).centralizerConj hr k hk hs b).val)).val := by
  let u := (D).symm ((fun j => ((b₀) j).symm (a j).val), b.val)
  have hu : ((R) (a,b)).val = u.val := rfl
  have hd : (D) u = ((fun j => ((b₀) j).symm (a j).val), b.val) := (D).apply_symm_apply _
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
  · have hb : ((D) u).2 = b.val := congrArg Prod.snd hd
    have hl : (A).LinearFrame ((D) m).2 ((D) y).2 (z i.val) := by
      unfold LinearFrame
      rw [E.middle_linearMatrix, E.middle_linearMatrix]
      exact hz i.val
    apply (A).linearMatrix_injective_of_neZero
    refine Eq.trans ?_ (LinearFrame.transport (A) hl hr hk ((A).mem_centralizer_iff.mp b.property)
      ((A).centralizerConj_matrixUnit hr k hk hs b)).symm
    rw [← hb, E.middle_linearMatrix, E.middle_linearMatrix]
    exact congrFun he i.val

/-- In the twisted case the middle component uses the norm conjugator of
the smaller group independently of the chosen block frame. -/
theorem twistedMiddle_transport {y : E.upper.standardLevi PL} (g : E.upper.H)
    (hg : MulAut.conj g (E.upper.matrixUnit (E.baseChange m.val)) = E.upper.matrixUnit (E.norm y.val))
    (hν : E.base.multiplier m.val = E.scalarNorm (E.upper.multiplier y.val)) (z : B.Levi E.upper.M)
    (hz : E.NormBlockFrame B P hP hPL m y z)
    (hr : (A).IsRegularSemisimple ((D) m).2) (k : (T).H)
    (hk : MulAut.conj k ((T).matrixUnit ((J).baseChange ((D) m).2)) =
      (T).matrixUnit ((J).norm ((U) y).2))
    (hs : (A).multiplier ((D) m).2 = (J).scalarNorm ((T).multiplier ((U) y).2))
    (a : E.LeadingReference hE w B ((D) m).1) (b : (A).centralizer ((D) m).2) :
    (E.twistedCentralizerConj hm g hg hν ((R) (a,b))).val =
      ((U).symm (E.leadingUpperMap hE w B ((D) m).1 (fun j => z j.val) a,
        ((J).twistedCentralizerConj hr k hk hs b).val)).val := by
  let u := (D).symm ((fun j => ((b₀) j).symm (a j).val), b.val)
  have hu : ((R) (a,b)).val = u.val := rfl
  have hd : (D) u = ((fun j => ((b₀) j).symm (a j).val), b.val) := (D).apply_symm_apply _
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
  · have hb : ((D) u).2 = b.val := congrArg Prod.snd hd
    have hl : (T).LinearFrame ((J).baseChange ((D) m).2) ((J).norm ((U) y).2) (z i.val) := by
      unfold LinearFrame
      rw [E.middle_extended_linearMatrix, E.normMiddle_linearMatrix]
      exact hz i.val
    have ht := ((A).mem_centralizer_iff.mp b.property).map (J).ambientExtend
    rw [← (J).baseChange_matrixUnit, ← (J).baseChange_matrixUnit] at ht
    have hu' := (J).twistedCentralizerConj_matrixUnit hr k hk hs b
    rw [← (J).baseChange_matrixUnit] at hu'
    apply (T).linearMatrix_injective_of_neZero
    refine Eq.trans ?_ (LinearFrame.transport (T) hl ((J).regular_baseChange hr) hk ht hu').symm
    rw [← hb, E.upperMiddle_linearMatrix, E.middle_extended_linearMatrix]
    exact congrFun he i.val

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
