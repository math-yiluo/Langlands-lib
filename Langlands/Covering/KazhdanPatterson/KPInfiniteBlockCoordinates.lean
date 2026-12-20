import Langlands.Covering.KazhdanPatterson.KPInfiniteBlockHeight
import Langlands.Covering.KazhdanPatterson.KPSplitInductionCoordinates

/-! # Archimedean induction in block determinant coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
open scoped Classical ContDiff Matrix.Norms.Operator
open MeasureTheory NumberField Topology

namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Global Langlands.Analysis
open Langlands.TraceFormula.RestrictedTensor Langlands.TraceFormula.ArchimedeanUnitary

variable (K : Type*) [Field K] [NumberField K] {n : ℕ} (B : BlockShape n)

local notation "V" => EuclideanSpace ℝ (Fin B.length)
local notation "G" => InfiniteAdelicGL K n
local notation "L" => standardInfiniteCompact K n
local notation "Y" => MonoidHom.ker (kpInfiniteBlockHeight K B)

/-- Inclusion of the subgroup of the parabolic with all block determinant
norms equal to one. -/
def kpInfiniteBlockKernel : Y →* G :=
  (B.parabolic (InfiniteAdeles K)).subtype.comp (kpInfiniteBlockHeight K B).ker.subtype

variable [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]
  (ν : Measure (standardInfiniteCompact K n)) [ν.IsHaarMeasure]

/-- One normalization of Haar measure on the kernel works simultaneously
for every smooth function of the logarithmic heights. -/
theorem exists_kpInfiniteBlockCoordinates :
    ∃ η : Measure Y, η.IsHaarMeasure ∧
      ∃ C : CompactInductionCoordinates m ν (η.prod (volume : Measure V)),
        (∀ k, C.k k = k.val) ∧ (∀ k z t, C.j (k,z,t) =
          (kpInfiniteBlockSection K B (Multiplicative.ofAdd t)).val * kpInfiniteBlockKernel K B z * k.val) ∧
        ∀ r : V → ℂ, ContDiff ℝ ∞ r → Nonempty (KPSplitInductionCoordinates C (kpInfiniteBlockKernel K B) r) := by
  let : SecondCountableTopology G := infiniteGL_secondCountableTopology K n
  obtain ⟨η,hη,C,hk,hj⟩ := (kpInfiniteBlockFactorization K B).exists_coordinates m ν
  refine ⟨η,hη,C,hk,hj,fun r hr => ⟨?_⟩⟩
  refine ⟨fun t => (kpInfiniteBlockSection K B (Multiplicative.ofAdd t)).val, ?_,
    smooth_kpInfiniteBlockSection K B,hr,(kpInfiniteBlockFactorization K B).proper,?_,?_⟩
  · exact congrArg Subtype.val (map_one (kpInfiniteBlockSection K B))
  · intro k z t
    rw [hk]
    exact hj k z t
  · rw [show C.k = Subtype.val from funext hk]
    exact continuous_subtype_val

variable [IsProbabilityMeasure ν]
  {F H D : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Group D]
  (r : EuclideanSpace ℝ (Fin B.length) → ℂ)
  (σ : (kpInfiniteBlockHeight K B).ker → F →L[ℂ] F)
  (π : EuclideanSpace ℝ (Fin B.length) → InfiniteAdelicGL K n →* H →L[ℂ] H)
  (τ : EuclideanSpace ℝ (Fin B.length) → D →* H →L[ℂ] H) (U : Subgroup D)
  (J : H →L[ℂ] Lp F 2 ν)

/-- Right translation in the compact picture on a total set. The functions
on the whole group obey the block transformation law pointwise. Only the
restrictions to the compact subgroup are interpreted modulo null sets. -/
def HasKPInfiniteBlockOrbits : Prop :=
  ∀ ξ, ∃ s : Set H, Dense (Submodule.span ℂ s : Set H) ∧ ∀ w ∈ s,
    ∃ f : C(G,F), (∀ᵐ k ∂ν, J w k = f k.val) ∧
      (∀ g : G, ∀ᵐ k ∂ν, J (π ξ g (fixedProjection ((τ ξ).comp U.subtype) w)) k = f (k.val * g)) ∧
      ∀ (k : L) (z : Y) (t : V),
        f ((kpInfiniteBlockSection K B (Multiplicative.ofAdd t)).val * kpInfiniteBlockKernel K B z * k.val) =
          fourierInducingAction (fun q => r q.2) σ ξ (z,t) (f k.val)

/-- Reduction to the smoothing property of the inducing representation on
its height kernel. Finite-dimensional inducing spaces satisfy it automatically. -/
theorem IsKPRapidAtLevel.of_infiniteBlocks (hπ : ∀ ξ, IsUnitaryRepresentation (π ξ))
    (R : Lp F 2 ν →L[ℂ] H) (hr : ∀ ξ w, (∀ u : U, τ ξ u w = w) → R (J w) = w)
    (hc : ∀ ξ g (u : U), π ξ g ∘L τ ξ u = τ ξ u ∘L π ξ g)
    (hw : ContDiff ℝ ∞ r) (hn : ∀ z w, ‖σ z w‖ = ‖w‖) (hm : ∀ w, Continuous (fun z => σ z w))
    (ho : HasKPInfiniteBlockOrbits K B ν r σ π τ U J)
    (hs : FiniteDimensional ℂ F ∨ ∀ η : Measure Y, η.IsHaarMeasure →
      IsKPFibreSmoothing η (kpInductionFibreCoordinates (kpInfiniteBlockKernel K B)) σ) :
    IsKPRapidAtLevel m π hπ τ U := by
  let : SecondCountableTopology G := infiniteGL_secondCountableTopology K n
  let : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology _
  let : CompactSpace L := isCompact_iff_compactSpace.mp (isCompact_standardInfiniteCompact K n)
  let : SecondCountableTopology (B.parabolic (InfiniteAdeles K)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology Y := TopologicalSpace.Subtype.secondCountableTopology _
  let : LocallyCompactSpace (B.parabolic (InfiniteAdeles K)) := (B.isClosed_parabolic _).locallyCompactSpace
  have hclosed : IsClosed (Y : Set (B.parabolic (InfiniteAdeles K))) :=
    isClosed_singleton.preimage (continuous_kpInfiniteBlockHeight K B)
  let : LocallyCompactSpace Y := hclosed.locallyCompactSpace
  obtain ⟨η,hη,C,hk,hj,hP⟩ := exists_kpInfiniteBlockCoordinates K B m ν
  obtain ⟨P⟩ := hP r hw
  have hmeas (w : F) : AEStronglyMeasurable (fun z => σ z w) η := (hm w).aestronglyMeasurable
  refine of_split P σ hn hmeas π hπ τ U J R hr hc ?_ ?_
  · intro ξ
    obtain ⟨s,hd,hf⟩ := ho ξ
    refine ⟨s,hd,fun w hw' => ?_⟩
    obtain ⟨f,hf₀,hfg,hfT⟩ := hf w hw'
    let a : C(G × L,F) := ⟨fun q => f (q.2.val * q.1), by fun_prop⟩
    refine ⟨a.curry,a.curry.continuous,?_,?_⟩
    · intro g
      apply Lp.ext
      filter_upwards [hfg g, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν (a.curry g)] with k h1 h2
      exact h1.trans h2.symm
    · intro x
      filter_upwards [hf₀] with k hk'
      apply Filter.Eventually.of_forall
      rintro ⟨z,t⟩
      change f (x.val * ((C.k x)⁻¹ * C.j (k,z,t))) = _
      rw [hk, mul_inv_cancel_left, hj, hk']
      exact hfT k z t
  · rcases hs with h | h
    · let A := ArchimedeanMatrix K n
      let : MeasurableSpace (A × A) := borel _
      let : BorelSpace (A × A) := ⟨rfl⟩
      apply IsKPFibreSmoothing.of_finiteDimensional η _ σ P.proper_fibre.continuous.measurable hn hmeas
      exact fun _ hc' => (P.proper_fibre.isCompact_preimage hc').measure_lt_top.ne
    · exact h η hη

end Langlands.KazhdanPatterson
