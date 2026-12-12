import Langlands.Covering.KazhdanPatterson.KPCoverNormCongruence

/-! # Smoothing test functions by compact traces on split congruence levels -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange
open MeasureTheory MeasureTheory.Measure HarmonicAnalysis UnitConjugation Character Set Function
  Filter Metric _root_.Topology
open scoped _root_.Topology

universe u v uW

section TraceSum

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- A finite sum of compact traces whose characters add up to a multiple of the indicator of a
compact open subgroup `J` acts as the identity, by convolution, on tests right invariant under
`J`. -/
private theorem traceSum_smooths (ν : Measure G) [ν.IsHaarMeasure] (f : SchwartzBruhat G)
    (K J : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hJ : IsCompact (J : Set G)) (hJK : J ≤ K)
    (hf : ∀ j : J, ∀ g, f (g * j.val) = f g)
    {I : Type*} (S : Finset I) (τ : I → SmoothRep.{0, _, _} ℂ K)
    [∀ j, FiniteDimensional ℂ (τ j)] (n : ℕ) (hn : n ≠ 0)
    (hSum : ∀ k : K, ∑ j ∈ S, (τ j).representation.character k =
      (J : Set G).indicator (fun _ => (n : ℂ)) k.val) :
    let a : ℂ := (ν.real (J : Set G) : ℂ)⁻¹ / n
    Hecke.TestFunction.convolution ν f (∑ j ∈ S, a •
      Character.compactTraceCosetTest K hK (τ j).representation (τ j).isSmooth 1) = f := by
  classical
  intro a
  let : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup K.toSubgroup)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hTest : (∑ j ∈ S, a •
      Character.compactTraceCosetTest K hK (τ j).representation (τ j).isSmooth 1) =
      Hecke.HeckeAlgebra.normalizedIndicator ν J hJ := by
    apply Hecke.TestFunction.ext
    intro g
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Hecke.HeckeAlgebra.normalizedIndicator_apply, Character.compactTraceCosetTest,
      Hecke.TestFunction.leftTranslate_one]
    by_cases hg : g ∈ K
    · let k : K := ⟨g, hg⟩
      have he (j : I) : SchwartzBruhat.extendZero K.isOpen
          (Character.compactTraceTest (τ j).representation (τ j).isSmooth) g =
          (τ j).representation.character k := by
        rw [SchwartzBruhat.extendZero_apply_of_mem K.isOpen _ hg, Character.compactTraceTest_apply]
        rfl
      simp only [he, ← Finset.mul_sum, hSum]
      by_cases hj : g ∈ J
      · simp only [show k.val = g from rfl, indicator_of_mem hj, mul_one]
        exact div_mul_cancel₀ _ hn'
      · simp [show k.val = g from rfl, indicator_of_notMem hj]
    · have hnot : g ∉ J := fun hj => hg (hJK hj)
      simp [SchwartzBruhat.extendZero_apply_of_not_mem K.isOpen _ hg, indicator_of_notMem hnot]
  rw [hTest]
  exact Hecke.HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant ν J hJ f hf

end TraceSum

section Smoothing

variable {F : Type u} {A : Type v} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
  [NormedRing A] [IsUltrametricDist A] [NormedAlgebra F A] [ProperSpace A]
  [MeasurableSpace A] [MeasurableSpace Aˣ]
  {G : Type v} [Group G] {q : G →* Aˣ} (D : LocalSplitData q)

local notation "L(" h ")" => OpenAddSubgroup.toAddSubgroup
  (IsUltrametricDist.closedBall_openAddSubgroup A h)

/-- Finite compact character expansions smooth arbitrary tests on the cover. -/
def CoverNormTraceSmoothingStatement {e : A → A → ℂ} (he : IsSelfDualBicharacter e)
    [CompleteSpace F] [FiniteDimensional F A] [SecondCountableTopology A]
    [CompactOpenExhaustion A] [BorelSpace A] [BorelSpace Aˣ] : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  ∀ [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsHaarMeasure],
  ExponentialProductStraighteningStatement F A →
  (∀ k : Aˣ, ∀ x z, e (conjugationHomeomorph k x) (conjugationHomeomorph k z) = e x z) →
  ∃ c : ℝ, ∃ hc : 1 ≤ c, ∃ ε > (0 : ℝ), max 1 ‖(1 : A)‖ * (c * ε) < 1 ∧
    ∀ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) (hcr : c * r < 1), r ≤ ε →
    ∀ hKr : (normUnitCongruence (R := A) hr.le hr₁ : Set Aˣ) ⊆ D.base,
      let K₀ := normUnitOpenSubgroup (A := A) hr hr₁
      let K' := coverNormUnit D hr hr₁
      let hK' := isCompact_coverNormUnit D hr hr₁ hKr
      let E := coverNormUnitEquiv D hr hr₁ hKr
      let B := normUnitCongruence (R := A) (mul_nonneg (zero_le_one.trans hc) hr.le) hcr
      ∀ f : SchwartzBruhat G,
        ∃ (s : ℝ) (hs : 0 < s), s < 1 ∧
        ∃ (I : Type v) (S : Finset I) (z : I → A) (J : I → Finset (AddChar L(hr) ℂ))
          (τ : I → SmoothRep.{0, v, v} ℂ K') (hFD : ∀ j, FiniteDimensional ℂ (τ j)) (a : ℂ),
          (∀ j ∈ S, z j ∈ he.annihilator (L(hs) : Set A)) ∧
          (∀ j ∈ S, (J j : Set (AddChar L(hr) ℂ)) = latticeCharacterOrbit he L(hr) B (z j)) ∧
          (∀ j ∈ S, ∀ (x : L(hr)) (k : K₀), (k.val : A) = NormedSpace.exp (x : A) →
            (τ j).representation.character (E k) = ∑ χ ∈ J j, χ x) ∧
          letI : ∀ j, FiniteDimensional ℂ (τ j) := hFD
          Hecke.TestFunction.convolution ν f (∑ j ∈ S, a •
            Character.compactTraceCosetTest K' hK' (τ j).representation (τ j).isSmooth 1) = f

theorem coverNormTraceSmoothing {e : A → A → ℂ} (he : IsSelfDualBicharacter e)
    (μ : Measure A) [μ.IsAddHaarMeasure] [CompleteSpace F] [FiniteDimensional F A]
    [SecondCountableTopology A] [CompactOpenExhaustion A] [BorelSpace A] [BorelSpace Aˣ] :
    CoverNormTraceSmoothingStatement (F := F) D he := by
  classical
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  intro _ _ _ _ ν _ hStraighten hInv
  obtain ⟨c, hc, ε, hε, hsmall, hExpansion⟩ :=
    normUnitLevelTraceExpansion (F := F) he μ hStraighten hInv
  refine ⟨c, hc, ε, hε, hsmall, fun r hr hr₁ hcr hεr hKr => ?_⟩
  let K₀ := normUnitOpenSubgroup (A := A) hr hr₁
  let K' := coverNormUnit D hr hr₁
  let hK' := isCompact_coverNormUnit D hr hr₁ hKr
  let E := coverNormUnitEquiv D hr hr₁ hKr
  change ∀ f : SchwartzBruhat G, _
  intro f
  obtain ⟨U, _, _, hU⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} K'
  have hfU := (hU f (Finset.mem_singleton_self f)).2
  have hIn : Subtype.val '' (D.lift ⁻¹' (U : Set G)) ∈ 𝓝 (1 : Aˣ) :=
    (D.base.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage D.isOpenEmbedding_lift.continuous)).mem_nhds
      ⟨1, show D.lift 1 ∈ U by rw [map_one]; exact U.one_mem, rfl⟩
  obtain ⟨s, hs, hs₁, hsU⟩ := exists_normUnitCongruence_subset hIn
  let J₀ := coverNormUnit D hr hr₁ ⊓ coverNormUnit D hs hs₁
  have hJ₀c : IsCompact (J₀ : Set G) := by
    change IsCompact ((K' : Set G) ∩ (coverNormUnit D hs hs₁ : Set G))
    exact hK'.inter_right (coverNormUnit D hs hs₁).isClosed
  have hJ₀K : J₀ ≤ K' := inf_le_left
  have hJ₀U : J₀ ≤ U := by
    intro x hx
    obtain ⟨g, hg, hxg⟩ := hx.2
    obtain ⟨y, hyU, hyx⟩ := hsU hg
    have hy : y = g := Subtype.ext hyx
    rw [← hxg, ← hy]
    exact hyU
  obtain ⟨I, S, z, J, τ, n, hn, hz, hOrbit, hFD, hEval, hSum⟩ :=
    hExpansion r hr hr₁ hcr hεr s hs hs₁
  let τ' (j : I) : SmoothRep.{0, v, v} ℂ K' := SmoothRep.of
    ((τ j).representation.comp E.symm.toMonoidHom)
    (isSmooth_comp E.symm.toMonoidHom E.symm.continuous (τ j).isSmooth)
  let hFD' (j : I) : FiniteDimensional ℂ (τ' j) := hFD j
  let : ∀ j, FiniteDimensional ℂ (τ' j) := hFD'
  let a : ℂ := (ν.real (J₀ : Set G) : ℂ)⁻¹ / n
  have hChar (j : I) (k : K') : (τ' j).representation.character k =
      (τ j).representation.character (E.symm k) := rfl
  refine ⟨s, hs, hs₁, I, S, z, J, τ', hFD', a, hz, hOrbit, ?_, ?_⟩
  · intro j hj x k hk
    rw [hChar, E.symm_apply_apply]
    exact hEval j hj x k hk
  have hMem (k : K') : E.symm k ∈ unitCongruenceLevel hr hr₁ hs hs₁ ↔ k.val ∈ J₀ := by
    obtain ⟨u, rfl⟩ := E.surjective k
    rw [E.symm_apply_apply]
    constructor
    · intro hk
      exact ⟨(E u).property, ⟨⟨u.val, hKr u.property⟩, hk, rfl⟩⟩
    · intro hk
      obtain ⟨g, hg, hge⟩ := hk.2
      have heq : g = ⟨u.val, hKr u.property⟩ := D.lift_injective hge
      subst g
      exact hg
  have hSum' (k : K') : ∑ j ∈ S, (τ' j).representation.character k =
      (J₀ : Set G).indicator (fun _ => (n : ℂ)) k.val := by
    simp only [hChar]
    refine (hSum (E.symm k)).trans ?_
    by_cases hk : k.val ∈ J₀
    · rw [indicator_of_mem hk, indicator_of_mem ((hMem k).mpr hk)]
    · rw [indicator_of_notMem hk, indicator_of_notMem (mt (hMem k).mp hk)]
  exact traceSum_smooths ν f K' J₀ hK' hJ₀c hJ₀K
    (fun j g => hfU ⟨j.val, hJ₀U j.property⟩ g) S τ' n hn hSum'

end Smoothing

end Langlands.KazhdanPatterson
