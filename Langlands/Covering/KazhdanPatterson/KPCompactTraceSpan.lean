import Langlands.Covering.KazhdanPatterson.KPTraceSpanRecovery
import Langlands.Covering.KazhdanPatterson.KPCoverCharacterReduction

/-! # Finite trace span on compact subsets at a common level -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange HarmonicAnalysis JacquetLanglands MeasureTheory Measure Set Function
  UnitConjugation _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

universe w

open Character TopologicalSpace

namespace KPLevelTraceFinite

universe v

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {U : OpenSubgroup H} {V Z : Set H}

theorem mono (h : KPLevelTraceFinite.{v,w} ν U Z) (hV : V ⊆ Z) :
    KPLevelTraceFinite.{v,w} ν U V := by
  obtain ⟨E, hE, hχ⟩ := h
  let i := Submodule.inclusion (show SchwartzBruhat.supportedIn V ≤ SchwartzBruhat.supportedIn Z
    from fun _ hf x hx => hV (hf x hx))
  exact ⟨E.map i.dualMap, Module.Finite.map _ _, fun π hπ hi hu => ⟨_, hχ π hπ hi hu, rfl⟩⟩

theorem conjugate (h : KPLevelTraceFinite.{v,w} ν U V) (a : H) :
    KPLevelTraceFinite.{v,w} ν U (Distribution.conjugationHomeomorph a ⁻¹' V) := by
  obtain ⟨E, hE, hχ⟩ := h
  let L := (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph a⁻¹)).toLinearMap
  let S := SchwartzBruhat.supportedIn (Distribution.conjugationHomeomorph a ⁻¹' V)
  have hL (f : S) : L f.val ∈ SchwartzBruhat.supportedIn V := by
    intro x hx
    have hx' := f.property (a⁻¹ * x * (a⁻¹)⁻¹) hx
    change a * (a⁻¹ * x * (a⁻¹)⁻¹) * a⁻¹ ∈ V at hx'
    simpa [mul_assoc] using hx'
  let i := (L.comp S.subtype).codRestrict (SchwartzBruhat.supportedIn V) hL
  refine ⟨E.map i.dualMap, Module.Finite.map _ _, fun π hπ hi hu => ⟨_, hχ π hπ hi hu, ?_⟩⟩
  exact LinearMap.ext fun f => (Distribution.isConjugationInvariant_iff _).mp
    (distribution_isConjugationInvariant ν π hπ) a⁻¹ f.val

theorem union (h : KPLevelTraceFinite.{v,w} ν U V) (h' : KPLevelTraceFinite.{v,w} ν U Z)
    (hc : IsClopen V) : KPLevelTraceFinite.{v,w} ν U (V ∪ Z) := by
  obtain ⟨E, hE, hχ⟩ := h
  obtain ⟨B, hB, hψ⟩ := h'
  let S := SchwartzBruhat.supportedIn (V ∪ Z)
  let L := (SchwartzBruhat.cutoff hc).comp S.subtype
  let i := L.codRestrict (SchwartzBruhat.supportedIn V)
    (fun f _ hx => SchwartzBruhat.mem_of_cutoff_ne_zero hc f.val hx)
  have hR (f : S) : (S.subtype - L) f ∈ SchwartzBruhat.supportedIn Z := by
    intro x hx
    change f.val x - V.indicator f.val x ≠ 0 at hx
    by_cases h : x ∈ V
    · simp [h] at hx
    · rw [indicator_of_notMem h, sub_zero] at hx
      exact (f.property x hx).resolve_left h
  let j := (S.subtype - L).codRestrict (SchwartzBruhat.supportedIn Z) hR
  have := Module.Finite.map E i.dualMap
  have := Module.Finite.map B j.dualMap
  refine ⟨E.map i.dualMap ⊔ B.map j.dualMap, inferInstance, fun π hπ hi hu => ?_⟩
  refine Submodule.mem_sup.mpr ⟨_, ⟨_, hχ π hπ hi hu, rfl⟩, _, ⟨_, hψ π hπ hi hu, rfl⟩, ?_⟩
  apply LinearMap.ext
  intro f
  let Δ := Character.distribution ν π hπ
  change Δ (L f) + Δ (f.val - L f) = Δ f.val
  rw [← map_add, add_sub_cancel]

theorem of_local (h : ∀ x : H, ∃ V : Set H, IsOpen V ∧ x ∈ V ∧ KPLevelTraceFinite.{v,w} ν U V)
    (hZ : IsCompact Z) : KPLevelTraceFinite.{v,w} ν U Z := by
  let p (K : Set H) := ∃ V, K ⊆ V ∧ IsClopen V ∧ KPLevelTraceFinite.{v,w} ν U V
  have hp : p Z := by
    refine hZ.induction_on (p := p) ?_ ?_ ?_ ?_
    · obtain ⟨W, hW, hx, hw⟩ := h 1
      obtain ⟨K, _, hK, _, hk⟩ := exists_compact_clopen (hW.mem_nhds hx)
      exact ⟨K, empty_subset _, hK, hw.mono hk⟩
    · rintro _ _ hs ⟨V, hV, hC, hv⟩
      exact ⟨V, hs.trans hV, hC, hv⟩
    · rintro _ _ ⟨V, hV, hC, hv⟩ ⟨W, hW, hD, hw⟩
      exact ⟨V ∪ W, union_subset_union hV hW, hC.union hD, hv.union hw hC⟩
    · intro x _
      obtain ⟨W, hW, hx, hw⟩ := h x
      obtain ⟨K, _, hK, hxK, hk⟩ := exists_compact_clopen (hW.mem_nhds hx)
      exact ⟨K, mem_nhdsWithin_of_mem_nhds (hK.isOpen.mem_nhds hxK), K, subset_rfl, hK, hw.mono hk⟩
  obtain ⟨V, hV, _, hv⟩ := hp
  exact hv.mono hV

end KPLevelTraceFinite

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} [NeZero n]
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (D : LocalSplitData (projection σ))

/-- The characters at each fixed open level have finite-dimensional restrictions
on every compact subset of this locally split cover. -/
def KPCompactTraceFiniteness : Prop :=
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := LocalFieldTopology.generalLinear_t2Space F r
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  haveI := D.t2Space
  haveI := D.locallyCompactSpace
  haveI := D.totallyDisconnectedSpace
  haveI := localSplit_secondCountableTopology σ D
  letI : MeasurableSpace σ.Extension := borel _
  haveI : BorelSpace σ.Extension := ⟨rfl⟩
  ∀ (ν : Measure σ.Extension) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (U : OpenSubgroup σ.Extension) (K : Set σ.Extension), IsCompact K → KPLevelTraceFinite.{0,w} ν U K

set_option maxHeartbeats 4600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem kpCompactTraceSpan (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) :
    KPCompactTraceFiniteness.{w} σ D := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  let Mat := Matrix (Fin r) (Fin r) F
  let G := GeneralLinear r F
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : IsModuleTopology F Mat := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  let : NormedRing Mat := finiteAlgebraNormedRing F Mat
  let : NormedAlgebra F Mat := finiteAlgebraNormedAlgebra F Mat
  let : IsUltrametricDist Mat := finiteAlgebraNormedRing_ultrametric F Mat
  let : ProperSpace Mat := FiniteDimensional.proper F Mat
  let : SecondCountableTopology Mat :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → F))
  let : MeasurableSpace Mat := borel Mat
  let : BorelSpace Mat := ⟨rfl⟩
  let : CompactOpenExhaustion Mat := compactOpenExhaustion_of_finiteDimensional F Mat
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace σ.Extension := borel _
  let : BorelSpace σ.Extension := ⟨rfl⟩
  obtain ⟨L⟩ := exists_coverExponentialChart (F := F) σ D hn hA
  intro ν _ _ U K hK
  refine KPLevelTraceFinite.of_local (fun x => ?_) hK
  obtain ⟨s, hs, hss⟩ := exists_semisimple_mem_cover_conjugacyClosure σ D hn x
  obtain ⟨V, hV, hsV, h⟩ := coverTraceSpanRecovery.{0,0,w} (F := F) (s := s) L ν U hss
  obtain ⟨_, hx, a, rfl⟩ := mem_closure_iff.mp hs V hV hsV
  exact ⟨_, hV.preimage (Distribution.conjugationHomeomorph a).continuous, hx, h.conjugate a⟩

end Langlands.KazhdanPatterson
