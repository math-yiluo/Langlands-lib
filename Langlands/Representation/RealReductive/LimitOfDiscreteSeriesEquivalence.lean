import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.LimitOfDiscreteSeries

/-! # Invariance of limit data under equivalence -/

noncomputable section

open Filter MeasureTheory Topology
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

section Frechet

variable {π σ : FrechetRepresentation.{v, w} G}
  (e : π.Space ≃L[ℂ] σ.Space)
  (he : ∀ (g : G) (x : π.Space), e (π.action g x) = σ.action g (e x))

include he in
private theorem hasLieDerivativeFrechet_intertwine {X : R.lieAlgebra} {x y : π.Space}
    (h : HasLieDerivativeFrechet R π X x y) : HasLieDerivativeFrechet R σ X (e x) (e y) := by
  have hFun :
      (fun t : ℝ => e (t⁻¹ • (π.action (R.exp (t • X)) x - x))) =
        fun t : ℝ => t⁻¹ • (σ.action (R.exp (t • X)) (e x) - e x) := by
    funext t
    rw [LinearMapClass.map_smul_of_tower e t⁻¹, map_sub]
    rw [he]
  unfold HasLieDerivativeFrechet at h ⊢
  rw [← hFun]
  exact (e.continuous.tendsto y).comp h

include he in
private theorem mem_harishChandraSpace_intertwine {x : π.Space}
    (hx : x ∈ harishChandraSpace R π) : e x ∈ harishChandraSpace R σ := by
  obtain ⟨hk, hs⟩ := (mem_harishChandraSpace_iff R π x).mp hx
  let T : Representation.IntertwiningMap (π.linearRepresentation.comp R.maximalCompact.subtype)
      (σ.linearRepresentation.comp R.maximalCompact.subtype) :=
    { toLinearMap := e.toLinearEquiv.toLinearMap
      isIntertwining' := fun k => LinearMap.ext (fun x => he (k : G) x) }
  refine (mem_harishChandraSpace_iff R σ (e x)).mpr
    ⟨Langlands.FiniteVectors.IsFiniteVector.map T hk, ?_⟩
  have hSmooth := (mem_smoothVectorsFrechet_iff R π x).mp hs
  have hIter (Xs : List R.lieAlgebra) :
      iteratedLieDerivativeFrechet R σ Xs (e x) =
        e (iteratedLieDerivativeFrechet R π Xs x) := by
    induction Xs with
    | nil => rfl
    | cons X Xs ih =>
      rw [iteratedLieDerivativeFrechet_cons, ih]
      exact (hasLieDerivativeFrechet_intertwine R e he ((hSmooth Xs).1 X)).lieDerivativeFrechet_eq
  refine (mem_smoothVectorsFrechet_iff R σ (e x)).mpr fun Xs => ⟨?_, ?_⟩
  · intro X
    rw [hIter Xs, hIter (X :: Xs)]
    exact hasLieDerivativeFrechet_intertwine R e he ((hSmooth Xs).1 X)
  · exact σ.continuous_action.comp (continuous_id.prodMk continuous_const)

/-- A continuous linear equivalence intertwining Fréchet actions restricts to
a complex-linear equivalence of the Harish-Chandra spaces. -/
def frechetHarishChandraSpaceEquiv : harishChandraSpace R π ≃ₗ[ℂ] harishChandraSpace R σ :=
  e.toLinearEquiv.ofSubmodules _ _ (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_harishChandraSpace_intertwine R e he hx
    · intro hy
      refine ⟨e.symm y, mem_harishChandraSpace_intertwine R e.symm ?_ hy,
        e.apply_symm_apply y⟩
      intro g x
      apply e.injective
      rw [e.apply_symm_apply, he, e.apply_symm_apply])

@[simp]
theorem coe_frechetHarishChandraSpaceEquiv (x : harishChandraSpace R π) :
    (frechetHarishChandraSpaceEquiv R e he x : σ.Space) = e x := rfl

end Frechet

variable {π σ : HilbertRepresentation.{v, w} G}

/-- Equivalent Hilbert representations carry the same limit data. -/
theorem RealReductiveGroup.isLimitOfDiscreteSeries_of_equivalent
    {t : LieSubalgebra ℝ R.lieAlgebra} {lam : t →ₗ[ℝ] ℂ} {Δ : Set (t →ₗ[ℝ] ℂ)}
    (h : R.IsLimitOfDiscreteSeries t lam Δ π) (hEq : π.IsEquivalent σ) :
    R.IsLimitOfDiscreteSeries t lam Δ σ := by
  obtain ⟨e, he⟩ := hEq
  obtain ⟨ht, hLam, hΔ, hDom, m, hm, hmDom, hmReg, mS, mB, μ, τ, hτ,
    F, hFDim, hFIrr, χ, hχ, ρ, d, ρτ, dτ, ρF, dF, hπ, hτHC, hFHC, hLowest, hImage⟩ := h
  let eF : π.toFrechet.Space ≃L[ℂ] σ.toFrechet.Space := e
  have heF (g : G) (x : π.toFrechet.Space) :
      eF (π.toFrechet.action g x) = σ.toFrechet.action g (eF x) := he g x
  let eHC := frechetHarishChandraSpaceEquiv R eF heF
  let ρ' := harishChandraKAction R σ.toFrechet
  let d' := harishChandraLieAction R σ.toFrechet
  have hσ : IsHarishChandraModuleOf R σ.toFrechet ρ' d' :=
    isHarishChandraModuleOf_harishChandra R σ.toFrechet
  have hK (k : R.maximalCompact) (x : harishChandraSpace R π.toFrechet) :
      eHC (ρ k x) = ρ' k (eHC x) := by
    apply Subtype.ext
    change eF (↑(ρ k x) : π.toFrechet.Space) = (ρ' k (eHC x) : σ.toFrechet.Space)
    rw [hπ.1, hσ.1]
    exact heF k x
  have hLie (Y : R.complexLieAlgebra) (x : harishChandraSpace R π.toFrechet) :
      eHC (d Y x) = d' Y (eHC x) := by
    induction Y using TensorProduct.inductionOn with
    | tmul z X =>
      have hZ : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hZ, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
      congr 1
      apply Subtype.ext
      change eF (↑(d ((1 : ℂ) ⊗ₜ[ℝ] X) x) : π.toFrechet.Space) =
        (d' ((1 : ℂ) ⊗ₜ[ℝ] X) (eHC x) : σ.toFrechet.Space)
      rw [hπ.2.1, hσ.2.1]
      exact (hasLieDerivativeFrechet_intertwine R eF heF
        (hasLieDerivativeFrechet_of_mem (HarishChandraSpace.smooth x.2) X)).lieDerivativeFrechet_eq.symm
    | add Y Z hY hZ => simp only [map_add, LinearMap.add_apply, hY, hZ]
  obtain ⟨T, hInj, hInterK, hInterLie, hRange⟩ := hImage
  refine ⟨ht, hLam, hΔ, hDom, m, hm, hmDom, hmReg, mS, mB, μ, τ, hτ,
    F, hFDim, hFIrr, χ, hχ, ρ', d', ρτ, dτ, ρF, dF, hσ, hτHC, hFHC, hLowest,
    T.comp eHC.symm.toLinearMap, hInj.comp eHC.symm.injective, ?_, ?_, ?_⟩
  · intro k y
    obtain ⟨x, rfl⟩ := eHC.surjective y
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hK, LinearEquiv.symm_apply_apply]
      using hInterK k x
  · intro Y y
    obtain ⟨x, rfl⟩ := eHC.surjective y
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hLie, LinearEquiv.symm_apply_apply]
      using hInterLie Y x
  · rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr eHC.symm.surjective,
      Submodule.map_top, hRange]

end Langlands.RealReductive
