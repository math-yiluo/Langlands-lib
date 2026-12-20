import Langlands.Covering.KazhdanPatterson.KPTraceSpinDeterminant
import Langlands.Covering.KazhdanPatterson.KPTraceSpinPolar
import Langlands.Covering.KazhdanPatterson.RealKPSpinPullback

/-! # The compact spin group in the real Kazhdan–Patterson cover -/

noncomputable section
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson
open NormalizedTwoCocycle.Extension
open KTheory (realQuadraticHilbertSymbol)
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinSLCocycleTopology
  realSpinKP_isTopologicalGroup

variable (m : ℕ) (c : ℤ)
local notation "Spin" => (RealCliffordSpin m)
local notation "σ" => (realSpinSLCocycle m)
local notation "τ" => (realSpinKPCocycle m c)
local notation "E" => (NormalizedTwoCocycle.Extension (realSpinKPCocycle m c))
local notation "e" => (realSpinSLCoordinateEquiv m)

private def spinSL : Spin →* (realSpinSLCocycle m).Extension :=
  (realSpinSLCoordinateEquiv m).toMonoidHom.comp (realSpinDeterminant m)

private theorem spinSL_proj (s : Spin) :
    (spinSL m s).right = determinantEmbedding (realSpinLinear m s) :=
  realSpinDeterminant_proj s

private theorem continuous_spinSL : Continuous (spinSL m) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun s : Spin => (e).symm (e (realSpinDeterminant m s)))
  simp only [MulEquiv.symm_apply_apply]
  exact continuous_realSpinDeterminant m

private theorem spinSL_scalar (a : rootsOfUnity 2 ℝ) :
    spinSL m (realCliffordSpinScalar m a) = inl σ a := by
  change e (realSpinDeterminant m (realCliffordSpinScalar m a)) = _
  rw [realSpinDeterminant_scalar, ← realSLSpinKernelEquiv_val]
  have h := (realSpinSection m).centralCoordinateEquiv_kernel (realSLSpinKernelEquiv (m+1)).symm
    (realSLSpinKernel_central (m+1)) (realSLSpinKernelEquiv (m+1) a)
  rw [MulEquiv.symm_apply_apply] at h
  exact h

/-- The compact spin homomorphism in real Kazhdan–Patterson cocycle coordinates. -/
def realSpinKPInclude : Spin →* E where
  toFun s := ⟨(spinSL m s).left, realSpinLinear m s⟩
  map_one' := by simp only [map_one]; rfl
  map_mul' s t := by
    apply NormalizedTwoCocycle.Extension.ext
    · change (spinSL m (s*t)).left = (spinSL m s).left * (spinSL m t).left *
        (σ (determinantEmbedding (realSpinLinear m s), determinantEmbedding (realSpinLinear m t)) *
          determinantTwist realQuadraticHilbertSymbol (c+1) (realSpinLinear m s, realSpinLinear m t))
      rw [determinantTwist_apply, realSpinLinear_det, realSpinLinear_det, map_one, one_zpow, mul_one,
        ← spinSL_proj, ← spinSL_proj, map_mul]
      rfl
    · exact map_mul (realSpinLinear m) s t

theorem realSpinKPInclude_proj (s : Spin) :
    projection τ (realSpinKPInclude m c s) = realSpinLinear m s := rfl

theorem realSpinKPInclude_scalar (a : rootsOfUnity 2 ℝ) :
    realSpinKPInclude m c (realCliffordSpinScalar m a) = inl τ a := by
  apply NormalizedTwoCocycle.Extension.ext
  · have h := congrArg NormalizedTwoCocycle.Extension.left (spinSL_scalar m a)
    exact h
  · exact realSpinLinear_scalar a

theorem continuous_realSpinKPInclude : Continuous (realSpinKPInclude m c) := by
  let f := (σ).twistedPullbackCoordinates (determinantTwist realQuadraticHilbertSymbol (c+1))
    determinantEmbedding
  have he : f ∘ realSpinKPInclude m c = fun s => (spinSL m s, realSpinLinear m s) := by
    funext s
    exact Prod.ext (NormalizedTwoCocycle.Extension.ext rfl (spinSL_proj m s).symm) rfl
  apply continuous_induced_rng.mpr
  change Continuous (f ∘ realSpinKPInclude m c)
  rw [he]
  exact (continuous_spinSL m).prodMk (continuous_realSpinLinear m)

theorem injective_realSpinKPInclude : Function.Injective (realSpinKPInclude m c) := by
  apply (injective_iff_map_eq_one _).mpr
  intro s hs
  have hk : s ∈ (realCliffordSpinScalar m).range := by
    rw [range_realCliffordSpinScalar, MonoidHom.mem_ker]
    apply Subtype.ext
    have he := congrArg (projection τ) hs
    rw [realSpinKPInclude_proj, map_one] at he
    exact congrArg Units.val he
  obtain ⟨a,rfl⟩ := hk
  rw [realSpinKPInclude_scalar, ← (inl τ).map_one] at hs
  rw [inl_injective τ hs, map_one]

/-- The real cocycle extension with triangular coordinates and its compact spin subgroup. -/
def realSpinKPModel : RealSpinCover m E := by
  let D := (RealTriangularLift.exists_of_covering (projection τ) (realSpinKP_isCoveringMap m c)).choose
  have hd : D.proj = projection τ :=
    (RealTriangularLift.exists_of_covering (projection τ) (realSpinKP_isCoveringMap m c)).choose_spec
  exact {
    toRealTriangularLift := D
    covering := by rw [hd]; exact realSpinKP_isCoveringMap m c
    surjective := by rw [hd]; exact projection_surjective _
    central := by
      rw [hd, ← range_inl_eq_ker_projection]
      rintro _ ⟨a,rfl⟩
      exact CentralTwoCocycle.inl_mem_center τ a
    j := realSpinKPInclude m c
    continuous_j := continuous_realSpinKPInclude m c
    injective_j := injective_realSpinKPInclude m c
    proj_j := fun s => by rw [hd, realSpinKPInclude_proj]; rfl
    kernel := by
      rw [hd, ← range_inl_eq_ker_projection]
      rintro _ ⟨a,rfl⟩
      exact ⟨_,realSpinKPInclude_scalar m c a⟩ }

theorem realSpinKPModel_proj : (realSpinKPModel m c).proj = projection τ :=
  (RealTriangularLift.exists_of_covering (projection τ) (realSpinKP_isCoveringMap m c)).choose_spec

theorem realSpinKPModel_scalar (a : rootsOfUnity 2 ℝ) :
    (realSpinKPModel m c).j (realCliffordSpinScalar m a) = inl τ a := realSpinKPInclude_scalar m c a

end Langlands.KazhdanPatterson
