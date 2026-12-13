import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Estimate
import Langlands.Shimura.Unitary.HarrisClozelLocalTraceStatement
import Langlands.BaseChange.RegularOrbitParameters
import Langlands.BaseChange.TwistedCharacter.LinearIndependence
import Langlands.HarmonicAnalysis.Distribution.TopologicalSupport

/-!
# Nonvanishing of the twisted trace in small regular neighbourhoods
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure
open scoped Matrix

namespace Langlands.Shimura.ClozelPadicPlace
open AlgebraInvolution Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.BaseChange

variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [CharZero k] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra k E] [FiniteDimensional k E] [IsModuleTopology k E]
  {n : ℕ} (σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) E))

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [CharZero k] [FiniteDimensional k E] in
private theorem continuous_theta : Continuous σ.inverseUnits := by
  have : IsModuleTopology k (Matrix (Fin n) (Fin n) E) :=
    inferInstanceAs (IsModuleTopology k (Fin n → Fin n → E))
  have h : Continuous σ.linear := IsModuleTopology.continuous_of_linearMap σ.linear
  exact Units.continuous_iff.2 ⟨h.comp Units.continuous_coe_inv, h.comp Units.continuous_val⟩

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [FiniteDimensional k E] in
private theorem regular_open : IsOpen {x | IsRegularSemisimple (σ.twistedNorm x)} := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  exact (isOpen_regularSemisimple (F := E) n).preimage (continuous_id.mul (continuous_theta σ))

variable [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
  [TotallyDisconnectedSpace (GeneralLinear n E)] [MeasurableSpace (GeneralLinear n E)]
  [BorelSpace (GeneralLinear n E)] {V : Type} [AddCommGroup V] [Module ℂ V]

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [CharZero k] [FiniteDimensional k E] in
private theorem trace_one (ρ : Representation ℂ (GeneralLinear n E) V)
    (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (I : Representation.Equiv ρ (ρ.comp σ.inverseUnits.toMonoidHom))
    (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure] :
    ∃ φ, twistedDistribution μ ρ hρ I.toLinearMap φ = 1 := by
  have hθ := exists_compact_openSubgroup_symm_mem σ.inverseUnits (continuous_theta σ) 2
    (by decide) (by
      intro x
      change σ.units ((σ.units x⁻¹)⁻¹) = x
      rw [← units_inv, inv_inv, units_units])
  obtain ⟨φ, hφ⟩ := exists_twistedDistribution_test_values μ σ.inverseUnits hθ
    (ι := Unit) (V := fun _ => V) (fun _ => ρ) (fun _ => hρ) (fun _ => hi)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => I.toLinearMap)
    (fun _ g => I.isIntertwining' g) (fun _ => I.toLinearEquiv.injective) (fun _ => 1)
  exact ⟨φ, hφ ()⟩

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [FiniteDimensional k E] in
omit [LocallyCompactSpace (GeneralLinear n E)] [TotallyDisconnectedSpace (GeneralLinear n E)]
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)] in
private theorem small_test {D : Distribution (GeneralLinear n E)} {δ : GeneralLinear n E}
    (hδ : IsRegularSemisimple (σ.twistedNorm δ)) (hs : δ ∈ Distribution.support D)
    (U : Set (GeneralLinear n E)) (ho : IsOpen U) (hu : δ ∈ U) :
    ∃ φ : SchwartzBruhat (GeneralLinear n E), Function.support φ ⊆ U ∧
      IsThetaRegularSupported σ φ ∧ D φ ≠ 0 := by
  by_contra! h
  apply (Distribution.not_mem_support_iff D δ).mpr _ hs
  refine ⟨_, ho.inter (regular_open σ), ⟨hu, hδ⟩, ?_⟩
  ext f
  let g := SchwartzBruhat.extendZero (ho.inter (regular_open σ)) f
  have hg : Function.support g ⊆ U ∩ {x | IsRegularSemisimple (σ.twistedNorm x)} := by
    intro x hx
    by_contra hx'
    exact hx (SchwartzBruhat.extendZero_apply_of_not_mem _ _ hx')
  exact h g (hg.trans Set.inter_subset_left) (fun _ hx => (hg hx).2)

/-- The twisted trace is nonzero on tests in arbitrarily small regular neighbourhoods
of a single point for the given intertwining equivalence and Haar measure. -/
theorem harrisClozelLocalTrace : HarrisClozelLocalTraceStatement := by
  intro k _ _ _ _ _ E _ _ _ _ _ _ _ _ c hc _ n
  have := LocalFieldTopology.generalLinear_t2Space E n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro V _ _ ρ hρ hi I μ _
  let σ := quasiSplitInvolution n c hc
  let D := twistedDistribution μ ρ hρ I.toLinearMap
  have hs : ∃ δ, IsRegularSemisimple (σ.twistedNorm δ) ∧ δ ∈ Distribution.support D := by
    by_contra! h
    let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
    have := LocalFieldTopology.t2Space E
    have := LocalFieldTopology.secondCountableTopology E
    let R := Matrix (Fin n) (Fin n) E
    have : LocallyCompactSpace R := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → E))
    have : SecondCountableTopology R := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → E))
    let : MeasurableSpace R := borel R
    have : BorelSpace R := ⟨rfl⟩
    obtain ⟨π,hp⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement E
    obtain ⟨f,hf⟩ := trace_one σ ρ hρ hi I μ
    obtain ⟨φ,he,hn⟩ := Lattice.cut_test hp ρ hρ (Measure.addHaar : Measure R) μ c hc
      I.toLinearMap (fun x => I.isIntertwining' x) hi f
    have hz : D (φ-f) = 0 := by
      apply Distribution.mem_supportedOn_support D
      intro g hg
      exact sub_eq_zero.mpr (he g (Classical.byContradiction fun hne => h g ((Lattice.detect_iff c hc g).mp hne) hg))
    rw [map_sub] at hz
    exact hn ((sub_eq_zero.mp hz).trans hf)
  obtain ⟨δ,hr,hd⟩ := hs
  exact ⟨δ,hr,small_test σ hr hd⟩

end Langlands.Shimura.ClozelPadicPlace
