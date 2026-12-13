import Langlands.BaseChange.Unitary.SimilitudeLeviReferenceEquiv

/-! # Block coordinates for transport by arbitrary regular frames -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

open Langlands.GeneralLinear Langlands.TraceFormula
open private ambientOfBlocks ambientOfBlocks_injective matrixUnit_eq_ambientOfBlocks
  exists_ambientOfBlocks_iff matrixUnit_baseChange_leviBlocks matrixUnit_norm_leviBlocks
  from Langlands.BaseChange.Unitary.SimilitudeLeviProductNorm

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel S n) (B : BlockShape n) (P : StandardLeviShape C.unitary)
  (hP : ∀ w, P.blocks w = B)

/-- The ambient element belongs to the standard Levi with prescribed linear blocks. -/
def HasLeviBlocks (g : C.G) (t : B.Levi C.M) : Prop :=
  ∃ x : C.standardLevi P, g = x.val ∧ C.leviBlocks B P hP x = t

private theorem hasLeviBlocks_of_eq {g : C.G} {t : B.Levi C.M}
    (h : C.matrixUnit g = ambientOfBlocks C B t) : C.HasLeviBlocks B P hP g t := by
  have hg : g ∈ C.standardLevi P := by
    apply (C.mem_standardLevi_iff P g).mpr
    intro w
    rw [hP w]
    exact (exists_ambientOfBlocks_iff C B _).mp ⟨t, h.symm⟩ w
  refine ⟨⟨g, hg⟩, rfl, ambientOfBlocks_injective C B ?_⟩
  rw [← matrixUnit_eq_ambientOfBlocks C B P hP]
  exact h

/-- On a regular commutant the action of a frame is determined by the image
of the regular element. -/
theorem conj_eq_on_regular {x : C.G} (hx : C.IsRegularSemisimple x) {a b t : C.H}
    (h : MulAut.conj a (C.matrixUnit x) = MulAut.conj b (C.matrixUnit x))
    (ht : Commute t (C.matrixUnit x)) : MulAut.conj a t = MulAut.conj b t := by
  have hc : Commute (b⁻¹ * a) (C.matrixUnit x) := by
    apply mul_inv_eq_iff_eq_mul.mp
    calc
      _ = b⁻¹ * MulAut.conj a (C.matrixUnit x) * b := by rw [MulAut.conj_apply]; group
      _ = _ := by rw [h, MulAut.conj_apply]; group
  have he := Commute.units_of_val (C.unitary.commute_of_commute_regular hx hc.units_val ht.units_val)
  simp only [MulAut.conj_apply]
  calc
    _ = b * ((b⁻¹ * a) * t) * a⁻¹ := by group
    _ = _ := by rw [he.eq]; group

private theorem hasLeviBlocks_conj {x g : C.G} (hx : C.IsRegularSemisimple x)
    {a : C.H} {s y z t : B.Levi C.M}
    (hs : C.matrixUnit x = ambientOfBlocks C B s)
    (ha : MulAut.conj a (C.matrixUnit x) = ambientOfBlocks C B y)
    (hz : ∀ i, MulAut.conj (z i) (s i) = y i)
    (ht : Commute (ambientOfBlocks C B t) (C.matrixUnit x))
    (hg : C.matrixUnit g = MulAut.conj a (ambientOfBlocks C B t)) :
    C.HasLeviBlocks B P hP g (fun i => MulAut.conj (z i) (t i)) := by
  have h : MulAut.conj a (C.matrixUnit x) = MulAut.conj (ambientOfBlocks C B z) (C.matrixUnit x) := by
    rw [ha, hs, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg _ (funext fun i => (hz i).symm)
  apply C.hasLeviBlocks_of_eq B P hP
  rw [hg, C.conj_eq_on_regular hx h ht, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]
  rfl

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Transport by any ordinary frame acts on Levi centralizers by each of the
chosen linear conjugators. -/
theorem centralizerConj_hasLeviBlocks {x y : C.standardLevi P}
    (hx : C.IsRegularSemisimple x.val) (a : C.H)
    (ha : MulAut.conj a (C.matrixUnit x.val) = C.matrixUnit y.val)
    (hν : C.multiplier x.val = C.multiplier y.val) (z : B.Levi C.M)
    (hz : ∀ i, MulAut.conj (z i) (C.leviBlocks B P hP x i) = C.leviBlocks B P hP y i)
    (t : C.centralizer x.val) (u : C.standardLevi P) (hu : t.val = u.val) :
    C.HasLeviBlocks B P hP (C.centralizerConj hx a ha hν t).val
      (fun i => MulAut.conj (z i) (C.leviBlocks B P hP u i)) := by
  have ht := C.mem_centralizer_iff.mp t.property
  rw [hu, matrixUnit_eq_ambientOfBlocks C B P hP u] at ht
  refine C.hasLeviBlocks_conj B P hP hx (matrixUnit_eq_ambientOfBlocks C B P hP x)
    (ha.trans (matrixUnit_eq_ambientOfBlocks C B P hP y)) hz ht ?_
  rw [C.centralizerConj_matrixUnit, hu, matrixUnit_eq_ambientOfBlocks C B P hP u]

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (E : UnramifiedSimilitudeDatum F n)
    (B : BlockShape n) (P : StandardLeviShape E.base.unitary) (hP : ∀ v, P.blocks v = B)
    (hPL : ∀ v, (E.upperLeviShape P).blocks v = B)

local notation "PL" => E.upperLeviShape P

set_option synthInstance.maxHeartbeats 150000 in
/-- For a twisted frame the block formula first extends the scalar coefficients
and then uses the chosen block conjugators of the ordered norm. -/
theorem twistedCentralizerConj_hasLeviBlocks {x : E.base.standardLevi P}
    {y : E.upper.standardLevi PL} (hx : E.base.IsRegularSemisimple x.val) (a : E.upper.H)
    (ha : MulAut.conj a (E.upper.matrixUnit (E.baseChange x.val)) = E.upper.matrixUnit (E.norm y.val))
    (hν : E.base.multiplier x.val = E.scalarNorm (E.upper.multiplier y.val)) (z : B.Levi E.upper.M)
    (hz : ∀ i, MulAut.conj (z i) (E.linearBlockExtend (B.size i) (E.base.leviBlocks B P hP x i)) =
      orderedNorm (E.linearBlockAction (B.size i)) E.degree (E.upper.leviBlocks B PL hPL y i))
    (t : E.base.centralizer x.val) (u : E.base.standardLevi P) (hu : t.val = u.val) :
    E.upper.HasLeviBlocks B PL hPL (E.twistedCentralizerConj hx a ha hν t).val
      (fun i => MulAut.conj (z i) (E.linearBlockExtend (B.size i) (E.base.leviBlocks B P hP u i))) := by
  have ht := (E.base.mem_centralizer_iff.mp t.property).map E.ambientExtend
  rw [← E.baseChange_matrixUnit, ← E.baseChange_matrixUnit, hu,
    matrixUnit_baseChange_leviBlocks E B P hP u] at ht
  refine E.upper.hasLeviBlocks_conj B PL hPL (E.regular_baseChange hx)
    (matrixUnit_baseChange_leviBlocks E B P hP x)
    (ha.trans (matrixUnit_norm_leviBlocks E B P hPL y)) hz ht ?_
  rw [E.twistedCentralizerConj_matrixUnit, ← E.baseChange_matrixUnit, hu,
    matrixUnit_baseChange_leviBlocks E B P hP u]

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
