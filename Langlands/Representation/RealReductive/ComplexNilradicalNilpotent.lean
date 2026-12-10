import Langlands.Representation.RealReductive.ComplexNilradical
import Langlands.Representation.Archimedean.ParabolicRootDecomposition
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # The complexified nilradical is a nilpotent Lie algebra

The nilradical `𝔫` of a parabolic pair is the sum of the eigenspaces of `ad H₀` for positive
eigenvalues. Bracketing with `𝔫` raises the eigenvalue by at least the smallest positive one,
and `ad H₀` has finitely many eigenvalues, so the lower central series of `𝔫_ℂ = ℂ ⊗ 𝔫`
reaches `0`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Filtration criterion for nilpotence.** If a Lie subalgebra `n` lies in `F 0`, bracketing
an element of `n ∩ F k` with `n` lands in `F (k + 1)`, and `F N = 0`, then `n` is nilpotent. -/
theorem isNilpotent_of_filtration {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (n : LieSubalgebra K L) (F : ℕ → Submodule K L) (h0 : ∀ y ∈ n, y ∈ F 0)
    (hstep : ∀ k, ∀ y ∈ n, ∀ x ∈ n, x ∈ F k → ⁅y, x⁆ ∈ F (k + 1)) (N : ℕ) (hN : F N = ⊥) :
    LieRing.IsNilpotent n := by
  have key : ∀ k, ∀ x ∈ LieModule.lowerCentralSeries K n n k, (x : L) ∈ F k := by
    intro k
    induction k with
    | zero => intro x _; exact h0 _ x.2
    | succ k ih =>
      intro x hx
      rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨y, -, w, hw, rfl⟩ := hz
        exact hstep k _ y.2 _ w.2 (ih w hw)
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul c a _ ha => exact Submodule.smul_mem _ c ha
  rw [LieRing.IsNilpotent, LieModule.isNilpotent_iff K]
  refine ⟨N, eq_bot_iff.mpr fun x hx => ?_⟩
  have h := key N x hx
  rw [hN, Submodule.mem_bot] at h
  exact (LieSubmodule.mem_bot x).mpr (Subtype.ext h)

section Eigenspaces

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- `ad H` is a derivation, so the bracket of eigenvectors for `μ` and `ν` is an eigenvector
for `μ + ν`. -/
theorem lie_mem_eigenspace_add (H : L) {μ ν : ℝ} {x y : L}
    (hx : x ∈ (LieAlgebra.ad ℝ L H).eigenspace μ) (hy : y ∈ (LieAlgebra.ad ℝ L H).eigenspace ν) :
    ⁅x, y⁆ ∈ (LieAlgebra.ad ℝ L H).eigenspace (μ + ν) := by
  rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hx hy ⊢
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, add_smul]

variable [FiniteDimensional ℝ L]

/-- For `H` in a finite-dimensional real Lie algebra, a decreasing filtration `F` with
`F N = 0` that contains the positive eigenspaces of `ad H` in `F 0` and is raised by one step
by bracketing with them: `F k` is the sum of the eigenspaces for eigenvalues at least
`(k + 1) δ`, `δ` being the smallest positive eigenvalue. -/
theorem exists_eigenspace_filtration (H : L) :
    ∃ (F : ℕ → Submodule ℝ L) (N : ℕ),
      (∀ y ∈ ⨆ μ : {μ : ℝ // 0 < μ}, (LieAlgebra.ad ℝ L H).eigenspace μ.val, y ∈ F 0) ∧
      (∀ k, ∀ y ∈ ⨆ μ : {μ : ℝ // 0 < μ}, (LieAlgebra.ad ℝ L H).eigenspace μ.val,
        ∀ x ∈ F k, ⁅y, x⁆ ∈ F (k + 1)) ∧
      F N = ⊥ := by
  set f := LieAlgebra.ad ℝ L H with hf
  have hfin := Module.End.finite_hasEigenvalue f
  let S : Set ℝ := {μ | f.HasEigenvalue μ ∧ 0 < μ}
  have hS : S.Finite := hfin.subset fun μ h => h.1
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ, 0 < μ → f.eigenspace μ ≠ ⊥ → δ ≤ μ := by
    rcases S.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun μ hμ hE => ?_⟩
      have hmem : μ ∈ S := ⟨Module.End.hasEigenvalue_iff.mpr hE, hμ⟩
      rw [h] at hmem
      exact hmem.elim
    · obtain ⟨μ₀, hμ₀, hmin⟩ := Set.exists_min_image S id hS h
      exact ⟨μ₀, hμ₀.2, fun μ hμ hE => hmin μ ⟨Module.End.hasEigenvalue_iff.mpr hE, hμ⟩⟩
  obtain ⟨b, hb⟩ := hfin.bddAbove
  have hbound (μ : ℝ) (hE : f.eigenspace μ ≠ ⊥) : μ ≤ b :=
    hb (Module.End.hasEigenvalue_iff.mpr hE)
  obtain ⟨N, hN⟩ := exists_nat_gt (b / δ)
  have hNδ : b < N * δ := (div_lt_iff₀ hδ).mp hN
  let F : ℕ → Submodule ℝ L := fun k =>
    ⨆ μ : {μ : ℝ // ((k : ℝ) + 1) * δ ≤ μ}, f.eigenspace μ.val
  have hmemF (k : ℕ) {μ : ℝ} (hμ : ((k : ℝ) + 1) * δ ≤ μ) {x : L} (hx : x ∈ f.eigenspace μ) :
      x ∈ F k :=
    (le_iSup (fun ν : {ν : ℝ // ((k : ℝ) + 1) * δ ≤ ν} => f.eigenspace ν.val) ⟨μ, hμ⟩) hx
  refine ⟨F, N, ?_, ?_, ?_⟩
  · intro y hy
    refine Submodule.iSup_induction _ (motive := fun y => y ∈ F 0) hy ?_ (zero_mem _)
      fun a c ha hc => add_mem ha hc
    intro μ y hyμ
    by_cases hy0 : y = 0
    · rw [hy0]
      exact zero_mem _
    · have hE : f.eigenspace μ.val ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨y, hyμ, hy0⟩
      exact hmemF 0 (by simpa using hδle μ.val μ.2 hE) hyμ
  · intro k y hy x hx
    refine Submodule.iSup_induction _ (motive := fun y => ⁅y, x⁆ ∈ F (k + 1)) hy ?_
      (by rw [zero_lie]; exact zero_mem _) fun a c ha hc => by rw [add_lie]; exact add_mem ha hc
    intro μ y hyμ
    refine Submodule.iSup_induction _ (motive := fun x => ⁅y, x⁆ ∈ F (k + 1)) hx ?_
      (by rw [lie_zero]; exact zero_mem _) fun a c ha hc => by rw [lie_add]; exact add_mem ha hc
    intro ν x hxν
    by_cases hy0 : y = 0
    · rw [hy0, zero_lie]
      exact zero_mem _
    · have hE : f.eigenspace μ.val ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨y, hyμ, hy0⟩
      have hμ := hδle μ.val μ.2 hE
      have hν := ν.2
      refine hmemF (k + 1) ?_ (lie_mem_eigenspace_add H hyμ hxν)
      push_cast
      linarith
  · refine iSup_eq_bot.mpr fun μ => ?_
    by_contra hE
    have h1 := hbound μ.val hE
    have h2 := μ.2
    have h3 : (N : ℝ) * δ ≤ ((N : ℝ) + 1) * δ := by nlinarith
    linarith

end Eigenspaces

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

/-- **The complexified nilradical `𝔫_ℂ` of a parabolic pair is a nilpotent Lie algebra.** -/
theorem isNilpotent_complexNilradical (P : ParabolicPair R) :
    LieRing.IsNilpotent P.complexNilradical := by
  obtain ⟨F, N, h0, hstep, hN⟩ :=
    exists_eigenspace_filtration (L := R.lieAlgebra) P.regularLie
  have hn (y : R.lieAlgebra) (hy : (y : 𝔸) ∈ P.nilradical) :
      y ∈ ⨆ μ : {μ : ℝ // 0 < μ},
        (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ.val := by
    have h : y ∈ P.nilradical.comap R.lieAlgebra.toSubmodule.subtype := hy
    rw [P.nilradical_comap_eq_iwasawaNilpotentSpace] at h
    exact h
  refine isNilpotent_of_filtration P.complexNilradical (fun k => (F k).baseChange ℂ) ?_ ?_ N ?_
  · rintro y ⟨a, rfl⟩
    induction a using TensorProduct.inductionOn with
    | tmul c y' =>
      rw [LinearMap.baseChange_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem _ (h0 _ (hn _ y'.2))
    | add a₁ a₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  · rintro k y ⟨a, rfl⟩ x - ⟨b, rfl⟩
    induction a using TensorProduct.inductionOn with
    | tmul c y' =>
      induction b using TensorProduct.inductionOn with
      | tmul d x' =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
          LieAlgebra.ExtendScalars.bracket_tmul]
        exact Submodule.tmul_mem_baseChange_of_mem _ (hstep k _ (hn _ y'.2) _ x'.2)
      | add b₁ b₂ h₁ h₂ => rw [map_add, lie_add]; exact add_mem h₁ h₂
    | add a₁ a₂ h₁ h₂ => rw [map_add, add_lie]; exact add_mem h₁ h₂
  · show (F N).baseChange ℂ = ⊥
    rw [hN, Submodule.baseChange_bot]

end ParabolicPair

end Langlands.RealReductive
