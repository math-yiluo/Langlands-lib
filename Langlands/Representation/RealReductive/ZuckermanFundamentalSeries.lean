import Langlands.Representation.RealReductive.ZuckermanUpwardTranslation
import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesStatement
import Langlands.Representation.RealReductive.CompactCartanSingularSimpleRoot
import Langlands.Representation.RealReductive.CompactCartanIntegralShift
import Langlands.Representation.Archimedean.RealGKSubmodule

/-! # The fundamental series from Zuckerman cohomology in a fixed chamber -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean RealReductiveGroup

universe u v w w'

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace GKModule

/-- The three representation-theoretic conditions on an upward translation. -/
def IsIrreducibleAdmissibleUnitary (X : GKModule.{u,v,w} R) : Prop :=
  X.IsIrreducible ∧ X.IsAdmissible ∧ R.harishChandraPair.IsUnitarizable X.compactAction X.lieAction

theorem IsEquivalent.irreducibleAdmissibleUnitary {X : GKModule.{u,v,w} R}
    {Y : GKModule.{u,v,w'} R} (h : X.IsEquivalent Y) (hY : Y.IsIrreducibleAdmissibleUnitary) :
    X.IsIrreducibleAdmissibleUnitary := by
  obtain ⟨e, hK, hL⟩ := h
  let E : X.compactAction.IntertwiningMap Y.compactAction :=
    ⟨e.toLinearMap, fun k => LinearMap.ext (hK k)⟩
  obtain ⟨hirr, hadm, b, hb⟩ := hY
  have := hirr.1
  refine ⟨⟨e.symm.injective.nontrivial, ?_⟩, hadm.of_injective E e.injective,
    b.comap E e.injective, ?_⟩
  · intro S hSK hSL
    have hs := hirr.2 (S.map e.toLinearMap)
      (by rintro k _ ⟨x, hx, rfl⟩; exact ⟨_, hSK k x hx, hK k x⟩)
      (by rintro Z _ ⟨x, hx, rfl⟩; exact ⟨_, hSL Z x hx, hL Z x⟩)
    rcases hs with hs | hs
    · left
      exact (Submodule.map_injective_of_injective e.injective) (hs.trans (Submodule.map_bot _).symm)
    · right
      apply top_unique
      intro x _
      obtain ⟨y, hy, he⟩ := (show e x ∈ S.map e.toLinearMap by rw [hs]; trivial)
      exact e.injective he ▸ hy
  · intro Z hZ x y
    change b.inner (e.toLinearMap _) (e.toLinearMap y) + b.inner (e.toLinearMap x) (e.toLinearMap _) = _
    rw [hL, hL]
    exact hb Z hZ _ _

end GKModule

namespace Zuckerman

variable (R) {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

/-- One degree and relative subalgebra realize the regular parameters in a
fixed chamber with the required spectrum and positive invariant forms. -/
def IsFundamentalSeriesFamily (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (X₀ : 𝔱)
    (t : LieSubalgebra ℂ R.kAlgebra) (q : ℕ) : Prop :=
  ∀ lam : 𝔱 →ₗ[ℝ] ℂ, R.IsRegularParameter 𝔱 lam → Δ = R.positiveRootsOfForm 𝔱 lam →
    R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ) →
    R.IsCompactCartanDominantIntegralWeight 𝔱 Δ (R.compactCartanLowestKTypeWeight Δ lam) →
    let X := lowestVermaGKModule R Δ X₀ lam t q
    X.IsIrreducibleAdmissibleUnitary ∧ R.HasBlattnerSpectrum 𝔱 lam X.lieAction

private theorem shift_conditions (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam μ : 𝔱 →ₗ[ℝ] ℂ} (hpos : Δ = R.positiveRootsOfForm 𝔱 lam)
    (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ))
    (hK : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ (R.compactCartanLowestKTypeWeight Δ lam))
    (hdom : R.IsDominant 𝔱 Δ μ) (hμ : R.IsAnalyticallyIntegral 𝔱 μ) :
    R.IsRegularParameter 𝔱 (lam + μ) ∧ Δ = R.positiveRootsOfForm 𝔱 (lam + μ) ∧
    R.IsAnalyticallyIntegral 𝔱 (lam + μ - rho Δ) ∧
    R.IsCompactCartanDominantIntegralWeight 𝔱 Δ (R.compactCartanLowestKTypeWeight Δ (lam + μ)) := by
  have hstrict : R.IsStrictlyDominant 𝔱 Δ lam := by
    rw [hpos]
    exact fun _ h => h.2
  obtain ⟨hr, hp⟩ := R.regular_shift_of_isDominant h𝔱 hΔ hdom hstrict
  rw [add_comm μ lam] at hr hp
  refine ⟨hr, hp.symm, ?_, ?_⟩
  · rw [show lam + μ - rho Δ = lam - rho Δ + μ by abel]
    exact (R.analyticallyIntegralForms 𝔱).add_mem hint hμ
  · rw [show R.compactCartanLowestKTypeWeight Δ (lam + μ) =
        R.compactCartanLowestKTypeWeight Δ lam + μ by unfold compactCartanLowestKTypeWeight; abel]
    refine ⟨fun α hα => ?_, (R.analyticallyIntegralForms 𝔱).add_mem hK.2 hμ⟩
    simpa only [rootPairing, LinearMap.add_apply, Complex.add_im] using
      add_nonneg (hK.1 α hα) (hdom α hα.1)

set_option maxHeartbeats 1000000 in
/-- A realization in each fixed chamber suffices for the full statement,
including all generalized central block translations. -/
theorem fundamentalSeries_of_family
    (h : ∀ (A : Type u) [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
      [TopologicalSpace A] [IsModuleTopology ℝ A] (G : Type v) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] (R : RealReductiveGroup A G) [ConnectedSpace G], R.IsInnerType →
      ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
      ∀ Δ, R.IsPositiveSystem 𝔱 Δ → ∃ (X₀ : 𝔱) (t : LieSubalgebra ℂ R.kAlgebra) (q : ℕ),
        R.IsRegularElement 𝔱 X₀ ∧ Δ = R.positiveRootsOf 𝔱 X₀ ∧
          IsFundamentalSeriesFamily R Δ X₀ t q) :
    CompactCartanFundamentalSeriesStatement.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R _ hI 𝔱 h𝔱 lam hreg hΔ
  dsimp only
  intro hint hK
  obtain ⟨X₀, t, q, hX₀, hΔX₀, hfamily⟩ := h A G R hI 𝔱 h𝔱 _ hΔ
  obtain ⟨⟨hi, ha, hu⟩, hs⟩ := hfamily lam hreg rfl hint hK
  refine ⟨lowestVermaGKModule R (R.positiveRootsOfForm 𝔱 lam) X₀ lam t q, hi, ha, hu, hs, ?_, ?_⟩
  · intro z
    rw [Algebra.algebraMap_eq_smul_one]
    exact lowestVermaModule_central R t q hI h𝔱 hΔ hX₀ hΔX₀ lam z
  · intro μ hdom hμ
    obtain ⟨hr, hp, hn, hk⟩ := shift_conditions R h𝔱 hΔ rfl hint hK hdom hμ
    obtain ⟨F, hF, he⟩ := exists_translation_lowestVermaGKModule R t q hI h𝔱 hΔ hX₀ hΔX₀
      rfl hint hdom hμ
    obtain ⟨hirr, hadm, hunit⟩ := he.irreducibleAdmissibleUnitary
      (hfamily (lam + μ) hr hp hn hk).1
    exact ⟨F, hF.1, hF.2.1, hF.2.2, hirr, hadm, hunit⟩

end Zuckerman
end Langlands.RealReductive
