import Langlands.BaseChange.CompactCharacterBound.PointwiseDescent
import Langlands.HarmonicAnalysis.Distribution.TensorProductProof
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Local test sections and transfer of finite trace span -/

noncomputable section

namespace Langlands.KazhdanPatterson

open HarmonicAnalysis BaseChange BaseChange.CompactCharacterBound
open MeasureTheory Function Set TopologicalSpace _root_.Topology
open Hecke.TestFunction (characteristic characteristic_apply)

set_option autoImplicit false

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A local right inverse of a test pushforward, with image supported in `U`. -/
def KPTestSection (P : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y) (U : Set X) (V : Set Y)
    (R : SchwartzBruhat.supportedIn V →ₗ[ℂ] SchwartzBruhat X) : Prop :=
  ∀ g, P (R g) = g.val ∧ R g ∈ SchwartzBruhat.supportedIn U

section Push

variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] [SecondCountableTopology Y]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
  {p : X → Y} {P : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y}

theorem exists_kpTestSection (hP : SchwartzBruhat.IsTestPushforward μ ν p P) (hp : Continuous p)
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ V : Set Y, IsOpen V ∧ p x ∈ V ∧ ∃ R, KPTestSection P U V R := by
  obtain ⟨K, hKc, hK, hxK, hKU⟩ := exists_compact_clopen (hU.mem_nhds hx)
  let φ := characteristic hK hKc
  obtain ⟨r, hr, hm⟩ := hP.exists_compactClopenDensity hp hK hKc
  let a := P φ (p x)
  let V : Set Y := {y | P φ y = a}
  have hV : IsOpen V := (P φ).locallyConstant.isOpen_fiber a
  have ha : a ≠ 0 := by
    intro ha
    have hv0 : (μ.restrict K).map p V = 0 := by
      rw [hm, withDensity_apply _ hV.measurableSet]
      apply setLIntegral_eq_zero hV.measurableSet
      intro y hy
      have h := (hr y).symm.trans (hy.trans ha)
      simpa using h
    rw [Measure.map_apply hp.measurable hV.measurableSet,
      Measure.restrict_apply (hp.measurable hV.measurableSet)] at hv0
    exact (hV.preimage hp).inter hK.2 |>.measure_pos μ ⟨x, rfl, hxK⟩ |>.ne' hv0
  let L : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat X := {
    toFun := fun g => ⟨fun z => φ z * g (p z), φ.locallyConstant.mul
      (g.locallyConstant.comp_continuous hp), φ.hasCompactSupport.mul_right⟩
    map_add' := fun g h => Hecke.TestFunction.ext fun z => mul_add _ _ _
    map_smul' := fun c g => Hecke.TestFunction.ext fun z => mul_left_comm _ _ _ }
  refine ⟨V, hV, rfl, a⁻¹ • L.comp (SchwartzBruhat.supportedIn V).subtype, ?_⟩
  rintro ⟨g, hg⟩
  let f := L g
  have hf : support (f : X → ℂ) ⊆ U := by
    intro z hz
    apply hKU
    by_contra h
    exact hz (by simp [f, L, φ, characteristic_apply, h])
  have hfg : P f = a • g := by
    apply Hecke.TestFunction.ext
    intro y
    have hprod : P f = ⟨fun y => P φ y * g y, (P φ).locallyConstant.mul g.locallyConstant,
        (P φ).hasCompactSupport.mul_right⟩ := by
      let q : LocallyConstant Y ℂ := ⟨fun y => P φ y * g y,
        (P φ).locallyConstant.mul g.locallyConstant⟩
      suffices hq : Distribution.density ν ⟨P f, (P f).locallyConstant⟩ =
          Distribution.density ν q from
        Hecke.TestFunction.ext fun t => congrArg (fun m : LocallyConstant Y ℂ => m t)
          (Distribution.RenardHaar.density_injective ν hq)
      ext k
      change (∫ y, P f y * k y ∂ν) = ∫ y, (P φ y * g y) * k y ∂ν
      let t : SchwartzBruhat Y := ⟨fun y => g y * k y, g.locallyConstant.mul k.locallyConstant,
        g.hasCompactSupport.mul_right⟩
      rw [hP f k, show (∫ y, (P φ y * g y) * k y ∂ν) = ∫ y, P φ y * t y ∂ν by
        congr 1
        funext y
        exact mul_assoc _ _ _]
      rw [hP φ t]
      congr 1
      funext z
      exact mul_assoc _ _ _
    rw [hprod]
    change P φ y * g y = a * g y
    by_cases hy : g y = 0
    · simp [hy]
    · rw [show P φ y = a from hg y hy]
  change P (a⁻¹ • f) = g ∧ a⁻¹ • f ∈ SchwartzBruhat.supportedIn U
  rw [map_smul, hfg, inv_smul_smul₀ ha]
  exact ⟨rfl, (SchwartzBruhat.supportedIn U).smul_mem _ (fun _ hz => hf hz)⟩

end Push

variable {Z K : Type*} [TopologicalSpace Z] [TopologicalSpace K]
  [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
  [T2Space Z] [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z]

/-- Local transfer of a space of slice distributions to distributions on the target. -/
theorem kpTraceSpan_of_section {j : K → Z} (hj : IsOpenEmbedding j)
    {P : SchwartzBruhat (X × Z) →ₗ[ℂ] SchwartzBruhat Y} {V : Set Y}
    {R : SchwartzBruhat.supportedIn V →ₗ[ℂ] SchwartzBruhat (X × Z)}
    (hR : KPTestSection P (univ ×ˢ range j) V R) (S : Distribution X)
    (W : Submodule ℂ (Distribution K)) (hW : FiniteDimensional ℂ W) :
    ∃ E : Submodule ℂ (Module.Dual ℂ (SchwartzBruhat.supportedIn V)),
      FiniteDimensional ℂ E ∧ ∀ (Δ : Distribution Y) (T : Distribution Z),
      Δ.comp P = Distribution.tensor S T → T.comp (openEmbeddingTestExtension hj) ∈ W →
      Δ.comp (SchwartzBruhat.supportedIn V).subtype ∈ E := by
  let B := (Distribution.partialApplyFst S).comp R
  have hB (g : SchwartzBruhat.supportedIn V) : support (B g : Z → ℂ) ⊆ range j := by
    intro z hz
    by_contra hn
    have he : SchwartzBruhat.sliceFst (R g) z = 0 := by
      apply Hecke.TestFunction.ext
      intro x
      exact of_not_not fun h => hn (((hR g).2 (x,z) h).2)
    apply hz
    change S (SchwartzBruhat.sliceFst (R g) z) = 0
    rw [he, map_zero]
  let L : SchwartzBruhat.supportedIn V →ₗ[ℂ] SchwartzBruhat K := {
    toFun := fun g => restrictAlong hj (B g) (hB g)
    map_add' := fun g h => Hecke.TestFunction.ext fun x => by
      simp [restrictAlong_apply]
    map_smul' := fun c g => Hecke.TestFunction.ext fun x => by
      simp [restrictAlong_apply] }
  refine ⟨W.map L.dualMap, Module.Finite.map _ _, fun Δ T h hT => ⟨_, hT, ?_⟩⟩
  apply LinearMap.ext
  intro g
  change T (openEmbeddingTestExtension hj (restrictAlong hj (B g) (hB g))) = Δ g.val
  rw [openEmbeddingTestExtension_restrictAlong]
  exact (Distribution.TensorProductProof.fubini X Z S T (R g)).2.symm.trans (by
    rw [← h, LinearMap.comp_apply, (hR g).1])

end Langlands.KazhdanPatterson
