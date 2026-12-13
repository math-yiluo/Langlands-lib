import Langlands.Covering.KazhdanPatterson.KPMeticLocalComponentLiftObstructionStatement
import Langlands.Covering.KazhdanPatterson.KPMeticComponentComparison
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.Representation.Character.SeparationProof
import Langlands.Topology.LocallyProfiniteProof

/-! # Cancellation and the trace of a compact open projector -/

noncomputable section

set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis CharacterSeparation
open NormalizedTwoCocycle.Extension (projection projection_surjective inl range_inl_eq_ker_projection)
open JacquetLanglands (IsRegularSemisimple HasCharacterValue)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

namespace MeticObstruction

theorem cancel {G : Type} [Group G] {n : ℕ} (x : G) (f w : G → ℂ)
    (S : Finset G) (hS : ∀ t, t ∈ S ↔ t ^ n = x ^ n)
    (k : ℕ) (u : Fin k → G → ℂ) (d : Fin k → Equiv.Perm S)
    (hf : ∀ t ∈ S, f t = ∑ i, u i t)
    (hd : ∀ i (t : S), u i (d i t) = -u i t ∧ w (d i t) = w t) :
    (∑ᶠ (t : G) (_ : t ^ n = x ^ n), f t * w t) = 0 := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · have hh : ∀ t ∈ S, (∑ᶠ (_ : t ^ n = x ^ n), f t * w t) = ∑ i, u i t * w t := by
      intro t ht
      rw [finsum_eq_if, ite_eq_left ((hS t).mp ht), hf t ht, Finset.sum_mul]
    rw [Finset.sum_congr rfl hh, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_attach]
    change (∑ t : S, u i t * w t) = 0
    have he := Equiv.sum_comp (d i) (fun t : S => u i t * w t)
    simp only [(hd i _).1, (hd i _).2, neg_mul, Finset.sum_neg_distrib] at he
    exact neg_eq_self.mp he
  · intro t ht
    apply (hS t).mpr
    by_contra he
    exact ht (by simp only [finsum_eq_if, ite_eq_right he])

/-- A nonzero trace test supported in any prescribed identity neighbourhood. -/
theorem exists_small_test {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible) {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ f : SchwartzBruhat G, Function.support (f : G → ℂ) ⊆ U ∧
      Character.distribution μ ρ hρ f ≠ 0 := by
  have := nontrivial_of_isIrreducible hi
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨L, hvL⟩ := hρ.1 v
  obtain ⟨K, hK, hKU⟩ := (Langlands.Topology.LocallyProfiniteProof.vanDantzig G).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib |>.2 _
      (Filter.inter_mem hU (L.isOpen.mem_nhds L.one_mem))
  have hvK : v ∈ fixedVectors ρ K.toSubgroup := fun k => hvL ⟨k, (hKU k.property).2⟩
  let _ := Hecke.cornerModule μ ρ hρ.1 K hK
  have := Hecke.cornerModule_isScalarTower μ ρ hρ.1 K hK
  have := hρ.2 K
  have hne : Nontrivial (fixedVectors ρ K.toSubgroup) :=
    ⟨⟨⟨v, hvK⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  refine ⟨Hecke.HeckeAlgebra.toTestFunction μ
    (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK 1), ?_, ?_⟩
  · intro x hx
    by_contra hxU
    have hxK : x ∉ (K : Set G) := fun h => hxU (hKU h).1
    apply hx
    change Hecke.HeckeAlgebra.normalizedIndicator μ K hK x = 0
    rw [Hecke.HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem hxK, mul_zero]
  rw [distribution_corner]
  have hid : Hecke.cornerAction μ ρ hρ.1 K hK 1 = LinearMap.id := by
    change DistribSMul.toLinearMap ℂ (fixedVectors ρ K.toSubgroup)
      (1 : Hecke.HeckeAlgebra.Corner μ K hK) = LinearMap.id
    ext x
    simp
  rw [hid, LinearMap.trace_id]
  exact_mod_cast (Module.finrank_pos (R := ℂ) (M := fixedVectors ρ K.toSubgroup)).ne'

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

theorem regular_ae (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection G)) (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI : MeasurableSpace G.Extension := borel G.Extension
    ∀ (μ : Measure G.Extension) [μ.IsHaarMeasure], ∀ᵐ g ∂μ, IsRegularSemisimple (projection G g) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  let : MeasurableSpace G.Extension := borel G.Extension
  have : BorelSpace G.Extension := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  intro μ hμ
  have := Measure.isHaarMeasure_map μ (projection G) D.continuous_projection
    (projection_surjective G) (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection G D hn)).2
  have ha : ∀ᵐ y ∂μ.map (projection G), IsRegularSemisimple y :=
    ae_iff.mpr ((BaseChange.regularSemisimpleOpenConull F r).2 _)
  exact ae_of_ae_map D.continuous_projection.measurable.aemeasurable ha

/-- Fibrewise cancellation would annihilate every sufficiently small trace test. -/
theorem no_lift (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {V W T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup T] [Module ℂ T]
    {π : Representation ℂ (GeneralLinear r F) V} {τ : Representation ℂ (GeneralLinear r F) W}
    {τt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension T}
    (e : π.Equiv τ) (hpair : HasKPPairedPowerFibers hn K H c π)
    (hdens : HasKPGenuineCharacterDensitiesAtOne (K.pointwiseMul (determinantTwist H c)) D ε)
    (hl : IsKPCharacterLift hn K H c D ε τt τ) : False := by
  let G := K.pointwiseMul (determinantTwist H c)
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G.Extension := borel _
  have : BorelSpace G.Extension := ⟨rfl⟩
  obtain ⟨hπ, U, hU, hpair⟩ := hpair
  obtain ⟨hi, hgen, _, ht, hτ, hrel⟩ := hl
  obtain ⟨Θ, O, hO, hden, hval⟩ := hdens _ τt ht hi hgen
  have hpre : projection G ⁻¹' U ∈ 𝓝 1 :=
    D.continuous_projection.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨f, hsupp, hne⟩ := exists_small_test Measure.haar ht hi (Filter.inter_mem hO hpre)
  apply hne
  rw [(hden Measure.haar).2 f (hsupp.trans Set.inter_subset_left)]
  apply integral_eq_zero_of_ae
  filter_upwards [regular_ae G D hn Measure.haar] with g hreg
  by_cases hg : f g = 0
  · exact mul_eq_zero_of_left hg _
  obtain ⟨hgO, hgU⟩ := hsupp hg
  obtain ⟨x, S, k, u, d, hx, hS, hf, hd⟩ := hpair _ hgU hreg
  have hregx : IsRegularSemisimple (x ^ n) := hx.symm ▸ hreg
  obtain ⟨a, b, ha, hb, heq⟩ := hrel x hregx
  have hS' : ∀ t, t ∈ S ↔ t ^ n = x ^ n := by rw [hx]; exact hS
  have hzero := cancel x (fun t => (kpWeylDiscriminantFactor t : ℂ) * b t)
    (fun t => (ε.val (kpTwistedStarLiftRatio hn K H c x t) : ℂ)) S hS' k u d
    (fun t ht' => hf t ht' _ ((JacquetLanglands.hasCharacterValue_iff_of_equivariant
      π hπ τ hτ e.toLinearEquiv (fun g v => DFunLike.congr_fun (e.isIntertwining' g) v)
      t _).mpr (hb t ((hS' t).mp ht'))))
    (fun i t => ⟨(hd i t).1, by rw [(hd i t).2]⟩)
  rw [hzero, mul_zero] at heq
  have haz := (mul_eq_zero.mp heq).resolve_left
    (Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos hregx).ne')
  have hk : g * (kpTwistedStarMap hn K H c x)⁻¹ ∈ (projection G).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, projection_kpTwistedStarMap, hx, mul_inv_cancel]
  rw [← range_inl_eq_ker_projection] at hk
  obtain ⟨ξ, hξ⟩ := hk
  have hv := BaseChange.hasCharacterValue_mul_left_of_scalar ha (hgen ξ)
  rw [hξ, inv_mul_cancel_right, haz, mul_zero] at hv
  exact mul_eq_zero_of_right _ ((hval g hgO hreg).unique hv)

end MeticObstruction

open KTheory GlobalClassFieldTheory.Reciprocity

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

theorem kpMeticLocalComponentLiftObstruction : KPMeticLocalComponentLiftObstructionStatement := by
  intro K _ _ _ n _ hζ r' hr c hc ρ hcoeff v ε hε ev hev hev' hbase D
    V W _ _ _ _ σ π hmet hi hq hpair hdens S hπ hold
  obtain ⟨q, hq⟩ := hq
  have hm := hπ.metic_of_surjection ev hmet q hq
  obtain ⟨T, _, _, τ, Tt, _, _, τt, hτ, hl⟩ :=
    hold K n hζ r' hr c hc ρ hcoeff v ε hε ev hev hev' hbase S hm D
  obtain ⟨e⟩ := hπ.nonempty_equiv ev hτ hi hl.2.2.1
  exact MeticObstruction.no_lift _ _ _ _ D _ e hpair hdens hl

end Langlands.KazhdanPatterson
