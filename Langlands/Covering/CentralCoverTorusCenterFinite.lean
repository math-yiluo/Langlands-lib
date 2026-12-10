import Langlands.Covering.CentralCoverEnvelopingAction
import Langlands.Covering.CentralCoverUniformGrowthFrechetInstances
import Langlands.Analysis.HolomorphicFamilyFiniteRank
import Langlands.Analysis.Meromorphic.CoordinateGluing
import Langlands.Analysis.Meromorphic.ContinuationUniqueness

/-! # Center-finiteness of holomorphic families of smooth covering functions

A smooth function `φ` on a finite central covering is `𝔷`-finite exactly when the functions
`z φ`, for `z` in the center of the complex enveloping algebra of `G(F∞)`, span a
finite-dimensional space (`isCenterFinite_iff_finiteDimensional_span_coverEnvelopingValue`).

For a family of functions `c(λ)` with local meromorphic germs in spaces of uniform moderate
growth, holomorphic on `D`, the functions `λ ↦ (z c(λ))(x)` are holomorphic on `D`. If `c(λ)`
is center-finite for `λ` in a set open and dense in coordinates, then by the finite-rank
propagation `Langlands.Analysis.finiteDimensional_span_of_holomorphic_family` it is
center-finite at every point of `D` (`forall_isCenterFinite_of_frechetGerms`).
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set Topology
open scoped CategoryTheory.MonObj Manifold ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G}
  {d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

section CenterSpan

omit [IsTopologicalGroup E] in
/-- The enveloping action on a smooth function is additive in the operator. -/
theorem coverEnvelopingValue_add {φ : E → ℂ} (hφ : IsSmoothFunction π φ)
    (D D' : AdelicEnvelopingAlgebra F G hsmooth) :
    coverEnvelopingValue hcalc hφ (D + D') =
      coverEnvelopingValue hcalc hφ D + coverEnvelopingValue hcalc hφ D' := by
  funext e
  simp only [coverEnvelopingValue, map_add, LinearMap.add_apply, Pi.add_apply]
  rfl

omit [IsTopologicalGroup E] in
/-- The enveloping action on a smooth function is homogeneous in the operator. -/
theorem coverEnvelopingValue_smul {φ : E → ℂ} (hφ : IsSmoothFunction π φ) (c : ℂ)
    (D : AdelicEnvelopingAlgebra F G hsmooth) :
    coverEnvelopingValue hcalc hφ (c • D) = c • coverEnvelopingValue hcalc hφ D := by
  funext e
  simp only [coverEnvelopingValue, map_smul, LinearMap.smul_apply, Pi.smul_apply]
  rfl

omit [IsTopologicalGroup E] in
/-- Every enveloping operator kills the zero function. -/
theorem coverEnvelopingValue_eq_zero_of_eq_zero (hπ : IsFiniteCentralCovering π) {ψ : E → ℂ}
    (hψ : IsSmoothFunction π ψ) (h0 : ψ = 0) (D : AdelicEnvelopingAlgebra F G hsmooth) :
    coverEnvelopingValue hcalc hψ D = 0 := by
  funext e
  have hzero : IsArchimedeanSlice π ψ e (0 : InfinitePlotSmoothFunctions F G).val := by
    rw [h0]
    exact Filter.Eventually.of_forall fun _ _ _ => rfl
  rw [coverEnvelopingValue_of_slice hcalc hπ hψ D hzero, map_zero]
  rfl

omit [IsTopologicalGroup E] in
/-- The action of the enveloping center on a smooth function, as a linear map. -/
private theorem exists_centerValueLinearMap {φ : E → ℂ} (hφ : IsSmoothFunction π φ) :
    ∃ T : AdelicEnvelopingCenter F G hsmooth →ₗ[ℂ] (E → ℂ),
      ∀ z, T z = coverEnvelopingValue hcalc hφ z.val :=
  ⟨{ toFun := fun z => coverEnvelopingValue hcalc hφ z.val
     map_add' := fun z w => coverEnvelopingValue_add hcalc hφ z.val w.val
     map_smul' := fun c z => coverEnvelopingValue_smul hcalc hφ c z.val }, fun _ => rfl⟩

omit [IsTopologicalGroup E] in
/-- A center-finite smooth function: its derivatives along the enveloping center span a
finite-dimensional space. -/
theorem finiteDimensional_span_coverEnvelopingValue_of_isCenterFinite
    (hπ : IsFiniteCentralCovering π) {φ : E → ℂ} (hφ : IsSmoothFunction π φ)
    (hZ : IsCenterFinite hsmooth hcalc π φ) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (range fun z : AdelicEnvelopingCenter F G hsmooth => coverEnvelopingValue hcalc hφ z.val)) := by
  obtain ⟨J, hJ, hAnn⟩ := hZ
  obtain ⟨T, hT⟩ := exists_centerValueLinearMap hcalc hφ
  have hle : J.restrictScalars ℂ ≤ LinearMap.ker T := by
    intro z hz
    rw [LinearMap.mem_ker, hT]
    funext x
    obtain ⟨h', hh'⟩ := hφ.2.1 x
    rw [coverEnvelopingValue_of_slice hcalc hπ hφ z.val hh']
    exact hAnn z hz x h' hh'
  have hrange : (range fun z : AdelicEnvelopingCenter F G hsmooth =>
      coverEnvelopingValue hcalc hφ z.val) = (LinearMap.range ((J.restrictScalars ℂ).liftQ T hle) :
        Set (E → ℂ)) := by
    rw [Submodule.range_liftQ, LinearMap.coe_range]
    exact congrArg Set.range (funext fun z => (hT z).symm)
  rw [hrange, Submodule.span_eq]
  exact Module.Finite.range _

/-- A smooth function whose derivatives along the enveloping center span a finite-dimensional
space is center-finite. -/
theorem isCenterFinite_of_finiteDimensional_span_coverEnvelopingValue
    (hπ : IsFiniteCentralCovering π) {φ : E → ℂ} (hφ : IsSmoothFunction π φ)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ
      (range fun z : AdelicEnvelopingCenter F G hsmooth => coverEnvelopingValue hcalc hφ z.val))) :
    IsCenterFinite hsmooth hcalc π φ := by
  obtain ⟨T, hT⟩ := exists_centerValueLinearMap hcalc hφ
  let J : Ideal (AdelicEnvelopingCenter F G hsmooth) :=
    { carrier := {z | coverEnvelopingValue hcalc hφ z.val = 0}
      zero_mem' := by
        change coverEnvelopingValue hcalc hφ (0 : AdelicEnvelopingCenter F G hsmooth).val = 0
        rw [← hT, map_zero]
      add_mem' := fun {z w} hz hw => by
        change coverEnvelopingValue hcalc hφ (z + w).val = 0
        rw [← hT, map_add, hT, hT, show coverEnvelopingValue hcalc hφ z.val = 0 from hz,
          show coverEnvelopingValue hcalc hφ w.val = 0 from hw, add_zero]
      smul_mem' := fun a z hz => by
        change coverEnvelopingValue hcalc hφ (a.val * z.val) = 0
        rw [coverEnvelopingValue_mul hcalc hπ hφ a.val z.val]
        exact coverEnvelopingValue_eq_zero_of_eq_zero hcalc hπ _
          (show coverEnvelopingValue hcalc hφ z.val = 0 from hz) a.val }
  refine ⟨J, ?_, fun z hz e h hh => ?_⟩
  · have hJT : J.restrictScalars ℂ = LinearMap.ker T := by
      ext z
      change coverEnvelopingValue hcalc hφ z.val = 0 ↔ T z = 0
      rw [hT]
    rw [hJT]
    have hle : LinearMap.range T ≤ Submodule.span ℂ
        (range fun z : AdelicEnvelopingCenter F G hsmooth => coverEnvelopingValue hcalc hφ z.val) := by
      rintro _ ⟨z, rfl⟩
      exact Submodule.subset_span ⟨z, (hT z).symm⟩
    have : Module.Finite ℂ (LinearMap.range T) := Submodule.finiteDimensional_of_le hle
    exact (Module.Finite.equiv_iff T.quotKerEquivRange).mpr this
  · change (plotSmoothEnvelopingAction F G hsmooth hcalc z.val h).val 1 = 0
    rw [← coverEnvelopingValue_of_slice hcalc hπ hφ z.val hh]
    exact congrFun (show coverEnvelopingValue hcalc hφ z.val = 0 from hz) e

/-- **Center-finiteness by the span of central derivatives.** -/
theorem isCenterFinite_iff_finiteDimensional_span_coverEnvelopingValue
    (hπ : IsFiniteCentralCovering π) {φ : E → ℂ} (hφ : IsSmoothFunction π φ) :
    IsCenterFinite hsmooth hcalc π φ ↔ FiniteDimensional ℂ (Submodule.span ℂ
      (range fun z : AdelicEnvelopingCenter F G hsmooth => coverEnvelopingValue hcalc hφ z.val)) :=
  ⟨finiteDimensional_span_coverEnvelopingValue_of_isCenterFinite hcalc hπ hφ,
    isCenterFinite_of_finiteDimensional_span_coverEnvelopingValue hcalc hπ hφ⟩

end CenterSpan

section Frechet

variable {N : ℕ} (rho : MatrixRepresentation G (Fin N))
  (σ : AdelicGroupPoints.rationalSubgroup F G →* E) (hN : 0 < N)
  (hrho : GroupScheme.IsClosedSubgroup rho) (R : ℝ) (L : Subgroup E)

omit [IsTopologicalGroup E] in
/-- An element of a space of uniform moderate growth of finite level is a smooth function. -/
theorem UniformGrowthFrechetSpace.isSmoothFunction_toFun (hL : IsFiniteLevelSubgroup π L)
    (w : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L) :
    IsSmoothFunction π (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L w) :=
  ⟨(w : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.2.1,
    fun e => ⟨_, sliceFamily_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L w e⟩, L, hL,
    (w : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.2.2.1⟩

omit [IsTopologicalGroup E] in
/-- On a space of uniform moderate growth of finite level, the value at a point of an
enveloping derivative is a continuous linear form. -/
theorem UniformGrowthFrechetSpace.exists_coverEnvelopingValueCLM (hπ : IsFiniteCentralCovering π)
    (hL : IsFiniteLevelSubgroup π L) (D : AdelicEnvelopingAlgebra F G hsmooth) (x : E) :
    ∃ ℓ : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ] ℂ, ∀ w,
      ℓ w = coverEnvelopingValue hcalc
        (UniformGrowthFrechetSpace.isSmoothFunction_toFun hcalc rho σ hN hrho R L hL w) D x := by
  have hpos : 0 < RepresentationGrowth.adelicSourceNorm F G rho (π x) ^ R :=
    Real.rpow_pos_of_pos (RepresentationGrowth.adelicSourceNorm_pos F G rho hN (π x)) R
  have hne : ((RepresentationGrowth.adelicSourceNorm F G rho (π x) ^ R : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨((RepresentationGrowth.adelicSourceNorm F G rho (π x) ^ R : ℝ) : ℂ) •
    (lp.evalCLM ℂ (fun _ : E => ℂ) ∞ x).comp
      (weightedDerivativeCLM hsmooth hcalc rho π σ hN hrho R L hπ.isCoveringMap D), fun w => ?_⟩
  have hh := sliceFamily_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L w x
  change ((RepresentationGrowth.adelicSourceNorm F G rho (π x) ^ R : ℝ) : ℂ) *
    weightedDerivative hsmooth hcalc rho π σ hN hrho R L D w x = _
  rw [weightedDerivative_apply, mul_comm, mul_assoc, inv_mul_cancel₀ hne, mul_one,
    coverEnvelopingValue_of_slice hcalc hπ _ D hh]

end Frechet

section Assembly

variable {N : ℕ} (rho : MatrixRepresentation G (Fin N))
  (σ : AdelicGroupPoints.rationalSubgroup F G →* E) (hN : 0 < N)
  (hrho : GroupScheme.IsClosedSubgroup rho)

/-- **Center-finiteness propagates along holomorphic families.** Let `c(λ)` be a family of
functions on the covering with local meromorphic germs in spaces of uniform moderate growth of
finite level, with domain of holomorphy `D` in coordinates. If `c(λ)` is center-finite for
`λ ∈ D ∩ D₁`, with `D₁` open and dense in coordinates, then `c(λ)` is center-finite for every
`λ ∈ D`. -/
theorem forall_isCenterFinite_of_frechetGerms {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (hπ : IsFiniteCentralCovering π) {c : X → E → ℂ} {D D₁ : Set X}
    (hgerm : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (s₀ : Fin n → ℂ),
      ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
            let D' : Set W := {s | e s.val ∈ D}
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
              ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
                (f s) = c (e s.val))
    (hD₁ : IsOpenDenseInCoordinates D₁)
    (hZ : ∀ lam ∈ D₁, lam ∈ D → IsCenterFinite hsmooth hcalc π (c lam)) :
    ∀ lam ∈ D, IsCenterFinite hsmooth hcalc π (c lam) := by
  classical
  intro lam hlam
  let e : (Fin (Module.finrank ℂ X) → ℂ) ≃ₗ[ℂ] X := (Module.finBasis ℂ X).equivFun.symm
  obtain ⟨W, hs₀W, R, L, hL, f, hmer, heq⟩ := hgerm _ e (e.symm lam)
  set D' : Set W := {s | e s.val ∈ D} with hD'
  have hD'o : IsOpen D' := hmer.1
  have hSo : IsOpen (Subtype.val '' D') := W.isOpen.isOpenMap_subtype_val _ hD'o
  have hs₀S : e.symm lam ∈ Subtype.val '' D' :=
    ⟨⟨e.symm lam, hs₀W⟩, show e (e.symm lam) ∈ D by rwa [LinearEquiv.apply_symm_apply], rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hSo _ hs₀S
  let B := Metric.ball (e.symm lam) ε
  have hBS : B ⊆ Subtype.val '' D' := hball
  have hmem : ∀ s ∈ B, ∃ hsW : s ∈ W, (⟨s, hsW⟩ : W) ∈ D' := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hBS hs
    exact ⟨t.2, ht⟩
  choose ℓ hℓ using fun (z : AdelicEnvelopingCenter F G hsmooth) (x : E) =>
    UniformGrowthFrechetSpace.exists_coverEnvelopingValueCLM hcalc rho σ hN hrho R L hπ hL z.val x
  let g : (Fin (Module.finrank ℂ X) → ℂ) → AdelicEnvelopingCenter F G hsmooth → E → ℂ :=
    fun s z x => extendOpens (B := W) (fun t : W => ℓ z x (f t)) s
  have hhol : ∀ z x, DifferentiableOn ℂ (fun s => g s z x) B := fun z x =>
    (differentiableOn_extendOpens hD'o fun t ht => hmer.2.2.1 (ℓ z x) t ht).mono hBS
  have hg : ∀ s (hs : s ∈ B), g s = fun z => coverEnvelopingValue hcalc
      (UniformGrowthFrechetSpace.isSmoothFunction_toFun hcalc rho σ hN hrho R L hL
        (f ⟨s, (hmem s hs).1⟩)) z.val := by
    intro s hs
    funext z x
    change extendOpens (B := W) (fun t : W => ℓ z x (f t)) ((⟨s, (hmem s hs).1⟩ : W) : _) = _
    rw [extendOpens_coe, hℓ]
  have hcenter : ∀ s (hs : s ∈ B), IsCenterFinite hsmooth hcalc π (c (e s)) ↔
      FiniteDimensional ℂ (Submodule.span ℂ (range (g s))) := by
    intro s hs
    rw [hg s hs, ← isCenterFinite_iff_finiteDimensional_span_coverEnvelopingValue hcalc hπ,
      heq _ (hmem s hs).2]
  have hne : (B ∩ e ⁻¹' D₁).Nonempty :=
    (hD₁ _ e).2.inter_open_nonempty B Metric.isOpen_ball ⟨_, Metric.mem_ball_self hε⟩
  have hfin := Langlands.Analysis.finiteDimensional_span_of_holomorphic_family g Metric.isOpen_ball
    (convex_ball _ _).isPreconnected hhol (hD₁ _ e).1 hne
    (fun s hs => (hcenter s hs.1).mp (hZ _ hs.2 (by
      obtain ⟨t, ht, hts⟩ := hBS hs.1
      rw [← hts]; exact ht)))
    (Metric.mem_ball_self hε)
  have := (hcenter _ (Metric.mem_ball_self hε)).mpr hfin
  rwa [LinearEquiv.apply_symm_apply] at this

end Assembly

end Langlands.Covering.CentralCover
