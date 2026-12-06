import Langlands.Representation.Archimedean.ContinuousCoinducedExponentialIntegral
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Trace

/-!
# Traces of integrated exponential twists in the compact picture

If the test function has finite span under left translation by `K` and the
inducing space is finite-dimensional, one fixed finite-dimensional space
contains the images of all the integrated operators. Their algebraic traces
on that space are entire.
-/

namespace Langlands.Archimedean

open ContRepresentation MeasureTheory Set

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] {K : Subgroup G}

/-- Left translation of a continuous test function by a compact subgroup element. -/
noncomputable def compactLeftTranslate (f : C(G, ℂ)) (k : K) : C(G, ℂ) :=
  ⟨fun g => f ((k : G)⁻¹ * g), f.continuous.comp (continuous_const.mul continuous_id)⟩

/-- The span in the continuous function space of the left translates of `f` by `K`. -/
noncomputable def compactLeftTranslateSpan (K : Subgroup G) (f : C(G, ℂ)) :
    Submodule ℂ C(G, ℂ) :=
  Submodule.span ℂ (range (compactLeftTranslate (K := K) f))

variable (f : C(G, ℂ))

private noncomputable def translateInSpan (k : K) : compactLeftTranslateSpan K f :=
  ⟨compactLeftTranslate f k, Submodule.subset_span (mem_range_self k)⟩

omit [T2Space G] in
private theorem continuous_translateInSpan : Continuous (translateInSpan (K := K) f) := by
  apply continuous_induced_rng.2
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (((continuous_subtype_val.comp continuous_fst).inv).mul continuous_snd)

variable [FiniteDimensional ℂ (compactLeftTranslateSpan K f)]

private noncomputable def translateEvaluation :
    ((compactLeftTranslateSpan K f) →ₗ[ℂ] V) →ₗ[ℂ] C(K, V) where
  toFun L := ⟨fun k => L (translateInSpan f k),
    L.continuous_of_finiteDimensional.comp (continuous_translateInSpan f)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A subspace containing every compactly translated amplitude. -/
noncomputable def compactTranslateRange : Submodule ℂ C(K, V) :=
  (translateEvaluation (K := K) (V := V) f).range

instance [FiniteDimensional ℂ V] : FiniteDimensional ℂ (compactTranslateRange (K := K) (V := V) f) := by
  let : Module.Free ℂ (compactLeftTranslateSpan K f) :=
    Module.Free.of_divisionRing ℂ (compactLeftTranslateSpan K f)
  let : FiniteDimensional ℂ (compactLeftTranslateSpan K f →ₗ[ℂ] V) :=
    Module.Finite.linearMap ℂ ℂ (compactLeftTranslateSpan K f) V
  exact LinearMap.finiteDimensional_range (translateEvaluation (K := K) (V := V) f)

omit [T2Space G] in
theorem compactTranslateAmplitude_mem_range (b : C(G, V)) (g : G) :
    compactTranslateAmplitude (K := K) f b g ∈ compactTranslateRange f := by
  refine ⟨{ toFun := fun t => t.val g • b g
            map_add' := fun t u => by simp [add_smul]
            map_smul' := fun c t => by simp [mul_smul] }, ?_⟩
  ext k
  rfl

variable [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [CompactSpace K]
  [FiniteDimensional ℂ V] {P : Subgroup G} {d : ℕ}
  {π : ContRepresentation ℂ P V} {σ : ContRepresentation ℂ (P ⊓ K : Subgroup G) V}
  (hσ : ∀ m : (P ⊓ K : Subgroup G), σ m = π (Subgroup.inclusion inf_le_left m))
  (hPK : Function.Surjective fun a : P × K => (a.1 : G) * (a.2 : G))
  (logP : P →ₜ* Multiplicative (Fin d → ℝ))
  (hlog : ∀ m : (P ⊓ K : Subgroup G), logP (Subgroup.inclusion inf_le_left m) = 1)
  (hP : IsClosed (P : Set G)) (hπ : Continuous fun x : P × V => π x.1 x.2)
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] (hf : HasCompactSupport f)

private local instance : CompleteSpace V := FiniteDimensional.complete ℂ V

local notation "SectionSpace" => σ.coindV (subgroupInclusionHom inf_le_right)
local notation "T" => coinducedExponentialTwistOperator hσ hPK logP hlog hP hπ μ f hf
local notation "R" => compactTranslateRange (K := K) (V := V) f

theorem coinducedExponentialTwistOperator_mem_range (z : Fin d → ℂ) (w : SectionSpace) :
    (T z w).val ∈ R := by
  rw [coinducedExponentialTwistOperator_eq_exponentialIntegral, Analysis.exponentialIntegral]
  let a := compactTranslateAmplitude (K := K) f
    (coinducedZeroTwistOrbitAtOne hσ hPK logP hlog hP hπ w)
  let q := coinductionRelativeComplexCoordinate hPK logP hlog hP
  let c : C(G, ℂ) := ⟨fun g => Complex.exp (∑ i, z i * q i g),
    Complex.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (q i).continuous)⟩
  change (∫ g, c g • a g ∂μ) ∈ R
  have hi : Integrable (fun g => c g • a g) μ :=
    (c.continuous.smul a.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_compactTranslateAmplitude (K := K) f _ hf).smul_left
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional R
  let : CompleteSpace R := FiniteDimensional.complete ℂ R
  have he : (R).subtypeL (p (∫ g, c g • a g ∂μ)) = ∫ g, c g • a g ∂μ := by
    rw [← p.integral_comp_comm hi, ← (R).subtypeL.integral_comp_comm (p.integrable_comp hi)]
    apply integral_congr_ae
    filter_upwards with g
    exact congrArg Subtype.val
      (hp ⟨c g • a g, (R).smul_mem _ (compactTranslateAmplitude_mem_range f _ g)⟩)
  rw [← he]
  exact (p _).property

/-- The common finite-dimensional range bound within the compact section space. -/
noncomputable def coinducedExponentialTwistTraceSpace
    (σ : ContRepresentation ℂ (P ⊓ K : Subgroup G) V) : Submodule ℂ C(K, V) :=
  R ⊓ σ.coindV (subgroupInclusionHom inf_le_right)

local notation "TraceSpace" => coinducedExponentialTwistTraceSpace f σ

instance : FiniteDimensional ℂ TraceSpace :=
  Submodule.finiteDimensional_of_le (show TraceSpace ≤ R from inf_le_left)

/-- The restriction of the integrated operator to its common finite-dimensional range bound. -/
noncomputable def coinducedExponentialTwistTraceOperator (z : Fin d → ℂ) :
    TraceSpace →ₗ[ℂ] TraceSpace :=
  ((SectionSpace).subtype.comp ((T z).comp (Submodule.inclusion inf_le_right))).codRestrict _
    (fun x => ⟨coinducedExponentialTwistOperator_mem_range f hσ hPK logP hlog hP hπ μ hf z _,
      (T z (Submodule.inclusion inf_le_right x)).property⟩)

local notation "Tfin" => coinducedExponentialTwistTraceOperator f hσ hPK logP hlog hP hπ μ hf

/-- The trace of the integrated operator on the common finite-dimensional range bound. -/
noncomputable def coinducedExponentialTwistTrace (z : Fin d → ℂ) : ℂ :=
  LinearMap.trace ℂ TraceSpace (Tfin z)

/-- A left-finite test function has an entire integrated trace for exponential twists
of a finite-dimensional inducing action. -/
theorem differentiable_coinducedExponentialTwistTrace :
    Differentiable ℂ (coinducedExponentialTwistTrace f hσ hPK logP hlog hP hπ μ hf) := by
  classical
  let b := Module.finBasis ℂ TraceSpace
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional TraceSpace
  change Differentiable ℂ (fun z => LinearMap.trace ℂ TraceSpace (Tfin z))
  simp only [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply]
  apply Differentiable.fun_sum
  intro i _
  have he (z : Fin d → ℂ) :
      Tfin z (b i) = p (T z (Submodule.inclusion inf_le_right (b i))).val :=
    (hp (Tfin z (b i))).symm
  simp_rw [he]
  exact (b.coord i).toContinuousLinearMap.differentiable.comp
    (p.differentiable.comp
      (differentiable_coinducedExponentialTwistOperator hσ hPK logP hlog hP hπ μ f hf _))

end Langlands.Archimedean
