import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizerSlice
import Langlands.BaseChange.Unitary.SimilitudeStableFibreTransport

/-! # Local constancy of regular similitude orbital sums -/

open Filter Langlands.HarmonicAnalysis Langlands.LocalField Set Topology

namespace Langlands.BaseChange.Unitary

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (i : D.extension.I) : T2Space (D.extension.B i) :=
  (D.extension.localData i).fieldT2

/-- In a neighbourhood of a regular parameter, the choice of normalized
orbital data can be continued with constant ordinary and twisted sums. -/
def SimilitudeRegularFibreLocalConstancy : Prop :=
  ∀ (γ : D.base.G) (hγ : D.base.IsRegularSemisimple γ)
    (a : SimilitudeRegularFibreChoices D γ) (o : SimilitudeRegularFibreMeasures D γ hγ a)
    (f : SchwartzBruhat D.base.G) (φ : SchwartzBruhat D.upper.G),
    ∀ᶠ x in 𝓝 γ, ∃ (hx : D.base.IsRegularSemisimple x) (b : SimilitudeRegularFibreChoices D x)
      (o' : SimilitudeRegularFibreMeasures D x hx b),
      o'.HasIntegrableOrbits f φ ∧ o'.ordinarySum f = o.ordinarySum f ∧ o'.twistedSum φ = o.twistedSum φ

/-- Local constancy on the regular semisimple locus follows from the
centralizer-power comparison and the open conjugation neighbourhood. -/
theorem similitudeRegularFibreLocalConstancy : SimilitudeRegularFibreLocalConstancy D := by
  intro γ hγ a o f φ
  let C := D.base.centralizer γ
  let γC : C := ⟨γ, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl γ)⟩
  let := D.base.centralizerCommGroup hγ
  have hd : D.degree ≠ 0 := D.cyclic.pos.ne'
  have hroots := D.base.hasSmallRoots_centralizer hγ hd
    (powerMapProperties_units_field F hd).hasSmallRoots
  have hsmall := SimilitudeRegularFibreChoices.eventually_translate_fibreSums hγ o f φ
  have hpow := hroots.2 _ hsmall
  let r : C ≃ₜ C := Homeomorph.mulRight γC
  have hs := r.isOpenMap.image_mem_nhds hpow
  change _ ∈ 𝓝 (1 * γC) at hs
  rw [one_mul] at hs
  obtain ⟨V, hV, hVsub⟩ := (mem_nhds_induced Subtype.val γC _).mp hs
  have hp := D.base.eventually_conjugate_into_regularCentralizer hγ
    (U := Set.univ) Filter.univ_mem (show V ∈ 𝓝 γ from hV)
  filter_upwards [hp, D.base.isOpen_regularSemisimple.mem_nhds hγ] with x hx hxr
  obtain ⟨k, -, y, hy, hyγ, hk⟩ := hx
  let yC : C := ⟨y, hyγ⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hEq⟩ := hVsub (show yC.val ∈ V from hy)
  have hηy : (SimilitudeRegularFibreChoices.translatedParameter u).val = y :=
    congrArg Subtype.val hEq
  obtain ⟨hη, hηsum⟩ := hu
  let b := a.translate hγ u hη
  obtain ⟨ob⟩ := ((similitudeRegularFibreNormalization D) _ hη).1 b
  have hstable : D.base.IsStablyConjugate (SimilitudeRegularFibreChoices.translatedParameter u).val x := by
    rw [hηy, ← hk]
    refine ⟨?_, D.base.matrixUnit k, ?_⟩
    · rw [map_mul, map_mul, map_inv, mul_comm (D.base.multiplier k), mul_assoc,
        mul_inv_cancel, mul_one]
    · rw [MulAut.conj_apply, map_mul, map_mul, map_inv]
  obtain ⟨c, oc, hi, hF, hL⟩ :=
    SimilitudeRegularFibreChoices.exists_measures_of_stablyConjugate hxr hstable ob f φ
  obtain ⟨hbi, hbF, hbL⟩ := hηsum ob
  exact ⟨hxr, c, oc, hi.mpr hbi, hF.trans hbF, hL.trans hbL⟩

end

end Langlands.BaseChange.Unitary
