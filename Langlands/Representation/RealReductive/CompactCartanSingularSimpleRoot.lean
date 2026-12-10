import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof
import Langlands.Representation.RealReductive.CompactCartanRootNegationProof
import Langlands.Representation.RealReductive.NondegenerateLimitExistenceStatement
import Mathlib.Data.Set.Finite.Lemmas

/-! # Singular walls and regular shifts at a compact Cartan -/

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {lam μ α : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

/-- Every root of a compact Cartan belongs to a positive system up to sign. -/
theorem mem_or_neg_mem_of_isPositiveSystem (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) (hα : R.IsRoot 𝔱 α) :
    α ∈ Δ ∨ -α ∈ Δ := by
  obtain ⟨X₀, hX₀, rfl⟩ := hΔ
  obtain ⟨hre, hneg⟩ := compactCartanRootNegation R 𝔱 h𝔱 α hα
  have him : (α X₀).im ≠ 0 := fun h =>
    hX₀ α hα (Complex.ext (by simpa using hre X₀) (by simpa using h))
  rcases lt_or_gt_of_ne him with hlt | hgt
  · exact Or.inr ⟨hneg, by simpa only [LinearMap.neg_apply, Complex.neg_im, neg_pos] using hlt⟩
  · exact Or.inl ⟨hα, hgt⟩

private theorem rootPairing_neg_of_isCartanSubalgebra (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (lam α : 𝔱 →ₗ[ℝ] ℂ) :
    R.rootPairing 𝔱 lam (-α) = -R.rootPairing 𝔱 lam α := by
  simp only [R.rootPairing_eq_im_apply_corootVector 𝔱 h𝔱, LinearMap.neg_apply, Complex.neg_im]

/-- A dominant singular parameter on a compact Cartan pairs to zero with a simple root. -/
theorem exists_simpleRoot_rootPairing_eq_zero (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) (hdom : R.IsDominant 𝔱 Δ lam)
    (hsing : ¬ R.IsRegularParameter 𝔱 lam) :
    ∃ α, IsSimpleRoot Δ α ∧ R.rootPairing 𝔱 lam α = 0 := by
  classical
  have hex : ∃ α, R.IsRoot 𝔱 α ∧ R.rootPairing 𝔱 lam α = 0 := by
    simpa only [IsRegularParameter, not_forall, not_not, not_imp, exists_prop] using hsing
  let S := {α ∈ Δ | R.rootPairing 𝔱 lam α = 0}
  have hS : S.Nonempty := by
    obtain ⟨α, hroot, hzero⟩ := hex
    rcases R.mem_or_neg_mem_of_isPositiveSystem h𝔱 hΔ hroot with hα | hα
    · exact ⟨α, hα, hzero⟩
    · exact ⟨-α, hα, by rw [R.rootPairing_neg_of_isCartanSubalgebra h𝔱.1, hzero, neg_zero]⟩
  have hfinite : S.Finite :=
    (compactCartanCharacterData R 𝔱 h𝔱).2.2.1.subset fun _ h =>
      IsPositiveSystem.isRoot R 𝔱 hΔ h.1
  obtain ⟨X₀, -, rfl⟩ := hΔ
  obtain ⟨α, hα, hmin⟩ := Set.exists_min_image S (fun β => (β X₀).im) hfinite hS
  refine ⟨α, ⟨hα.1, ?_⟩, hα.2⟩
  intro β hβ γ hγ heq
  have hsum : R.rootPairing 𝔱 lam β + R.rootPairing 𝔱 lam γ = 0 := by
    have h := hα.2
    rw [heq] at h
    simpa only [R.rootPairing_eq_im_apply_corootVector 𝔱 h𝔱.1, LinearMap.add_apply,
      Complex.add_im] using h
  have hβzero : R.rootPairing 𝔱 lam β = 0 :=
    ((add_eq_zero_iff_of_nonneg (hdom β hβ) (hdom γ hγ)).mp hsum).1
  have heval : (α X₀).im = (β X₀).im + (γ X₀).im := by
    simp only [heq, LinearMap.add_apply, Complex.add_im]
  apply not_lt_of_ge (hmin β ⟨hβ, hβzero⟩)
  rw [heval]
  exact lt_add_of_pos_right (β X₀).im hγ.2

/-- For a nondegenerate dominant singular parameter, a simple root on its wall is noncompact. -/
theorem exists_noncompact_simpleRoot_rootPairing_eq_zero (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) (hdom : R.IsDominant 𝔱 Δ lam)
    (hsing : ¬ R.IsRegularParameter 𝔱 lam) (hnd : R.IsNondegenerateParameter 𝔱 lam Δ) :
    ∃ α, IsSimpleRoot Δ α ∧ ¬ R.IsCompactRoot 𝔱 α ∧ R.rootPairing 𝔱 lam α = 0 := by
  obtain ⟨α, hα, hzero⟩ := R.exists_simpleRoot_rootPairing_eq_zero h𝔱 hΔ hdom hsing
  exact ⟨α, hα, fun hc => hnd α hα hc hzero, hzero⟩

/-- Strict dominance means positive pairing with every positive root. -/
def IsStrictlyDominant (𝔱 : LieSubalgebra ℝ R.lieAlgebra)
    (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (lam : 𝔱 →ₗ[ℝ] ℂ) : Prop :=
  ∀ α ∈ Δ, 0 < R.rootPairing 𝔱 lam α

/-- Adding a strictly dominant form to a dominant form gives a regular parameter in the same
chamber. -/
theorem regular_shift_of_isDominant (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) (hdom : R.IsDominant 𝔱 Δ lam)
    (hμ : R.IsStrictlyDominant 𝔱 Δ μ) :
    R.IsRegularParameter 𝔱 (lam + μ) ∧ R.positiveRootsOfForm 𝔱 (lam + μ) = Δ := by
  have hpos : ∀ α ∈ Δ, 0 < R.rootPairing 𝔱 (lam + μ) α := by
    intro α hα
    simpa only [rootPairing, LinearMap.add_apply, Complex.add_im] using
      add_pos_of_nonneg_of_pos (hdom α hα) (hμ α hα)
  have hneg (α : 𝔱 →ₗ[ℝ] ℂ) (hα : -α ∈ Δ) : R.rootPairing 𝔱 (lam + μ) α < 0 := by
    have h := hpos _ hα
    rwa [R.rootPairing_neg_of_isCartanSubalgebra h𝔱.1, neg_pos] at h
  refine ⟨fun α hα => ?_, Set.ext fun α => ?_⟩
  · rcases R.mem_or_neg_mem_of_isPositiveSystem h𝔱 hΔ hα with hα | hα
    · exact (hpos _ hα).ne'
    · exact (hneg _ hα).ne
  · refine ⟨fun hα => ?_, fun hα => ⟨IsPositiveSystem.isRoot R 𝔱 hΔ hα, hpos _ hα⟩⟩
    rcases R.mem_or_neg_mem_of_isPositiveSystem h𝔱 hΔ hα.1 with h | h
    · exact h
    · exact ((hneg _ h).not_gt hα.2).elim

/-- If the complexified compact Lie algebra is the whole Lie algebra, there are no nondegenerate
dominant singular parameters. -/
theorem nondegenerateLimitExistence_of_kAlgebra_eq_top
    (hk : R.kAlgebra.toSubmodule = ⊤) : NondegenerateLimitExistenceStatement.{u, v, w} R := by
  intro _ 𝔱 lam Δ h𝔱 hΔ hdom _ hsing hnd
  obtain ⟨α, hα, hnc, _⟩ := R.exists_noncompact_simpleRoot_rootPairing_eq_zero h𝔱 hΔ hdom hsing hnd
  exact (hnc ⟨IsPositiveSystem.isRoot R 𝔱 hΔ hα.1, by rw [hk]; exact le_top⟩).elim

end Langlands.RealReductive.RealReductiveGroup
