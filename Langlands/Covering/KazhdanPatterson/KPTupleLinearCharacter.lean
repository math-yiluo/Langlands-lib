import Langlands.Covering.KazhdanPatterson.KPInducedLiftAssembly
import Langlands.Covering.KazhdanPatterson.KPTameInducedStar
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryParametersProof
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.IrreducibleLine

/-! # The tuple principal series character in a second field model -/

noncomputable section

set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands BaseChange
open Unramified Unramified.SphericalExistence PadicField.TopologicalData

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (e : E.Carrier ≃+* F) (he : Continuous e) (he' : Continuous e.symm)
  {r : ℕ} (z : Fin (r+1) → ℂˣ)

/-- The linear tuple principal series pulled along the given field identification. -/
def kpTupleLinearSeries := show Representation ℂ (GeneralLinear (r+1) F) _ from
  (principalSeriesOfTuple E z).comp
  (Matrix.GeneralLinearGroup.map e.symm.toRingHom)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
include he he' in
theorem kpTupleLinearSeries_admissible : IsAdmissible (kpTupleLinearSeries E e z) :=
  isAdmissible_comp_continuousMulEquiv _ (GeneralLinear.fieldEquiv (r+1) e.symm he' he)
    (principalSeriesOfTuple_isAdmissible E z)

private abbrev lines (i : Fin (r+1)) : Representation ℂ (GeneralLinear 1 F) ℂ :=
  (blockCharacters E z i).comp (GeneralLinear.fieldEquiv 1 e.symm he' he).toMonoidHom

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem line_trace (i : Fin (r+1)) (a : Fˣ) :
    LinearMap.trace ℂ ℂ (lines E e he he' z i (scalar a)) = (kpTransportCharacter E e (z i) a : ℂ) := by
  change LinearMap.trace ℂ ℂ ((Unramified.character E (z i) (Matrix.GeneralLinearGroup.det
    (Matrix.GeneralLinearGroup.map e.symm.toRingHom (scalar a : GeneralLinear 1 F))) : ℂ) •
      (1 : Module.End ℂ ℂ)) = _
  rw [Matrix.GeneralLinearGroup.map_det, Matrix.GeneralLinearGroup.det_scalar,
    Fintype.card_fin, pow_one, map_smul]
  simp [kpTransportCharacter]

include he he' in
/-- Compute the ordinary tuple character from a complete system of singleton classes. -/
theorem kpTupleLinearSeries_character {k : ℕ} (x : GeneralLinear (r+1) F)
    (hx : IsRegularSemisimple x) (d : Fin k → Fin (r+1) → Fˣ)
    (hd : IsLeviClassSystem (singletons (r+1)) x (fun j => singletonLevi F (d j))) :
    HasCharacterValue (kpTupleLinearSeries E e z) (kpTupleLinearSeries_admissible E e he he' z)
      x (kpTupleLeviSum (fun i => kpTransportCharacter E e (z i)) d 1) := by
  let B := singletons (r+1)
  let ρ := lines E e he he' z
  have hρ (i) : IsAdmissible (ρ i) := isAdmissible_comp_continuousMulEquiv _
    (GeneralLinear.fieldEquiv 1 e.symm he' he) (blockCharacters_isAdmissible E z i)
  have hi (i) : (ρ i).IsIrreducible :=
    Representation.isIrreducible_of_complex_finrank_eq_one _ (Module.finrank_self ℂ)
  let L : (kpTupleLinearSeries E e z).Equiv
      ((LocalFieldData.ofInstances F).normalizedProductInduced B (V := fun _ => ℂ) ρ) :=
    kpNormalizedProductInducedFieldEquiv e.symm he' he B (V := fun _ => ℂ) (blockCharacters E z)
  simp only [kpTupleLeviSum, pow_one]
  refine InducedLift.linear_value B (V := fun _ => ℂ) ρ _ (Nat.succ_pos r) hρ hi L _ x hx
    _ hd (fun j i => (kpTransportCharacter E e (z i) (d j i) : ℂ)) ?_
  intro j i
  rw [← line_trace E e he he' z i (d j i)]
  exact hasCharacterValue_trace (ρ i) (hρ i) _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpTransportCharacter_eq_of_pow_eq {n : ℕ} [NeZero n] (a : ℂˣ) (u v : Fˣ)
    (h : u ^ n = v ^ n) : kpTransportCharacter E e a u = kpTransportCharacter E e a v := by
  change a ^ E.canonicalTopologicalData.ord (e.symm u) = a ^ E.canonicalTopologicalData.ord (e.symm v)
  have h' := congrArg (fun x : Fˣ => E.canonicalTopologicalData.ord (e.symm x)) h
  simp only [Units.val_pow_eq_pow_val, map_pow] at h'
  rw [← zpow_natCast, ← zpow_natCast, PadicField.TopologicalData.ord_zpow,
    PadicField.TopologicalData.ord_zpow] at h'
  exact congrArg (fun m : ℤ => a ^ m) (mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast NeZero.ne n) h')

end Langlands.KazhdanPatterson
