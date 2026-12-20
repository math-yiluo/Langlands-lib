import Langlands.Covering.KazhdanPatterson.KPBlockParameterRestriction
import Langlands.Analysis.CompactRegularSmoothing

/-! # Compact regular models for normalized block induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
open scoped Classical Matrix.Norms.Operator ContDiff
open MeasureTheory Topology

namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Global Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.ArchimedeanUnitary

variable {F X : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- A proper coordinate map pulls continuous compactly supported tests back
to the group on which the compact averaging criterion applies. -/
theorem IsKPFibreSmoothing.of_averages {Y V : Type*} [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : Measure Y) [η.IsHaarMeasure] (i : Y → V) (hi : IsProperMap i)
    (σ : Y →* F →L[ℂ] F) (hn : ∀ y w, ‖σ y w‖ = ‖w‖) (hc : ∀ w, Continuous fun y => σ y w)
    {θ : Measure X} [IsProbabilityMeasure θ] (j : X → Y) (hj : Continuous j)
    (ha : HasHilbertSchmidtAverages θ j σ) : IsKPFibreSmoothing η i σ := by
  intro g hg hs
  have h : HasCompactSupport (g ∘ i) :=
    HasCompactSupport.of_support_subset_isCompact (hi.isCompact_preimage hs)
      (fun _ h => subset_tsupport g h)
  exact ⟨_,ha.integrated hj η hn hc _ (hg.continuous.comp hi.continuous) h, fun _ => rfl⟩

variable (K : Type*) [Field K] [NumberField K] {n : ℕ} (B : BlockShape n)
  [Group X] [IsTopologicalGroup X]

local notation "Q" => B.parabolic (InfiniteAdeles K)
local notation "Y" => MonoidHom.ker (kpInfiniteBlockHeight K B)
local notation "A" => Fin B.length → ℝ

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
  [IsTopologicalGroup X] in
/-- A compact group maps into the height kernel under every continuous
homomorphism to the block parabolic. -/
theorem kpInfiniteBlockHeight_compact (j : X →* Q) (hj : Continuous j) (x : X) :
    kpInfiniteBlockHeight K B (j x) = 1 := by
  let h (k : X) := (kpInfiniteBlockHeight K B (j k)).toAdd
  have hc : Continuous h := (continuous_kpInfiniteBlockHeight K B).comp hj
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.norm.continuousOn
  have he : h (y * y) = (2 : ℝ) • h y := by
    simp only [h, map_mul, two_smul]
    rfl
  have hm : ‖h (y*y)‖ ≤ ‖h y‖ := hy (Set.mem_univ _)
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hm
  apply Multiplicative.toAdd.injective
  change h x = 0
  exact norm_le_zero_iff.mp ((show ‖h x‖ ≤ ‖h y‖ from hy (Set.mem_univ _)).trans (by linarith))

/-- Corestriction of a compact parabolic model to the kernel of all
logarithmic block determinants. -/
def kpCompactBlockInclusion (j : X →* Q) (hj : Continuous j) : X →* Y :=
  j.codRestrict _ (fun x => kpInfiniteBlockHeight_compact K B j hj x)

variable [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]
  (ν : Measure (standardInfiniteCompact K n)) [ν.IsHaarMeasure]
  (ρ : B.parabolic (InfiniteAdeles K) →* F →L[ℂ] F) (hn : ∀ (z : MonoidHom.ker (kpInfiniteBlockHeight K B)) w, ‖ρ z.val w‖ = ‖w‖)
  (hm : ∀ w, Continuous (fun z : MonoidHom.ker (kpInfiniteBlockHeight K B) => ρ z.val w))
  (θ : Measure X) [IsProbabilityMeasure θ] [θ.IsMulLeftInvariant] [θ.IsMulRightInvariant]
  [θ.WeaklyRegular] (j : X →* B.parabolic (InfiniteAdeles K)) (hj : Continuous j)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] (I : F →ₗᵢ[ℂ] Lp E 2 θ)
  (hI : ∀ k w, (I (ρ (j k) w) : X → E) =ᵐ[θ] fun x => I w (x * k))

include m ν hn hm hj hI in
/-- The fibre hypothesis for all Haar normalizations follows from a compact
right regular model of finite multiplicity on the inducing space. -/
theorem IsKPFibreSmoothing.of_compactBlocks (η : Measure Y) [η.IsHaarMeasure] :
    IsKPFibreSmoothing η (kpInductionFibreCoordinates (kpInfiniteBlockKernel K B))
      (fun z => ρ z.val) := by
  let : SecondCountableTopology (InfiniteAdelicGL K n) := infiniteGL_secondCountableTopology K n
  let : SecondCountableTopology Q := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology Y := TopologicalSpace.Subtype.secondCountableTopology _
  let : LocallyCompactSpace Q := (B.isClosed_parabolic _).locallyCompactSpace
  have hclosed : IsClosed (Y : Set Q) := isClosed_singleton.preimage (continuous_kpInfiniteBlockHeight K B)
  let : LocallyCompactSpace Y := hclosed.locallyCompactSpace
  obtain ⟨_,_,_,_,_,hc⟩ := exists_kpInfiniteBlockCoordinates K B m ν
  obtain ⟨P⟩ := hc (fun _ => 1) contDiff_const
  let σ := ρ.comp (kpInfiniteBlockHeight K B).ker.subtype
  let l := kpCompactBlockInclusion K B j hj
  have hl : Continuous l := hj.subtype_mk _
  exact IsKPFibreSmoothing.of_averages η _ P.proper_fibre σ hn hm l hl
    (HasHilbertSchmidtAverages.of_isometry θ l σ (fun k => hn (l k))
      (fun w => (hm w).comp hl) I hI)

variable [IsProbabilityMeasure ν]
  {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Group D]

include hn hm hj hI in
/-- A regular model for the compact action on the inducing space suffices
for rapid decay of the normalized block family at a fixed finite level. -/
theorem IsKPRapidAtLevel.of_regularBlocks
    (π : A → InfiniteAdelicGL K n →* H →L[ℂ] H) (hπ : ∀ a, IsUnitaryRepresentation (π a))
    (τ : A → D →* H →L[ℂ] H) (U : Subgroup D)
    (J : H →L[ℂ] Lp F 2 ν) (R : Lp F 2 ν →L[ℂ] H)
    (hr : ∀ a w, (∀ u : U, τ a u w = w) → R (J w) = w)
    (hc : ∀ a g (u : U), π a g ∘L τ a u = τ a u ∘L π a g)
    (ho : HasKPNormalizedBlockOrbits K B ν ρ π τ U J) : IsKPRapidAtLevel m π hπ τ U := by
  refine of_normalizedBlocks B ν ρ π hπ τ U J R hr hc hn hm ho (Or.inr ?_)
  intro η hη
  exact IsKPFibreSmoothing.of_compactBlocks K B m ν ρ hn hm θ j hj I hI η

end Langlands.KazhdanPatterson
