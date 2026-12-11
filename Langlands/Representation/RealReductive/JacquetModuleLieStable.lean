import Langlands.Representation.RealReductive.ComplexNilradicalNilpotent
import Langlands.Representation.RealReductive.JacquetModule
import Langlands.Representation.RealReductive.IwasawaLieAlgebra

/-! # The Jacquet module is stable under the Lie algebra

`ad 𝔫_ℂ` is nilpotent on `𝔤_ℂ`: bracketing with `𝔫` raises the eigenvalue of `ad H₀` by at
least the smallest positive eigenvalue, and the eigenvalues are bounded. Hence
`π(Y) 𝔫^{j+p} X ⊆ 𝔫^j X` for every `Y ∈ 𝔤_ℂ`, and the transpose of `π(Y)` preserves the
Jacquet module `X^*[𝔫]` (Wallach 1988, Lemma 4.1.4, first assertion, printed p. 110). -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section Eigenspaces

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- For `H` in a finite-dimensional real Lie algebra `L` such that `ad H` is diagonalizable
with real eigenvalues, a decreasing filtration `F` of `L` with `F 0 = L` and `F N = 0` that is
raised by one step by bracketing with the positive eigenspaces of `ad H`: `F k` is the sum of
the eigenspaces for eigenvalues at least `k δ + c`, `δ` being the smallest positive eigenvalue
and `c` a lower bound of all eigenvalues. -/
theorem exists_eigenspace_filtration_of_iSup_eq_top (H : L)
    (hH : (⨆ μ : ℝ, (LieAlgebra.ad ℝ L H).eigenspace μ) = ⊤) :
    ∃ (F : ℕ → Submodule ℝ L) (N : ℕ), F 0 = ⊤ ∧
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
  obtain ⟨c, hc⟩ := hfin.bddBelow
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - c) / δ)
  have hNδ : b - c < N * δ := (div_lt_iff₀ hδ).mp hN
  let F : ℕ → Submodule ℝ L := fun k =>
    ⨆ μ : {μ : ℝ // (k : ℝ) * δ + c ≤ μ}, f.eigenspace μ.val
  have hmemF (k : ℕ) {μ : ℝ} (hμ : (k : ℝ) * δ + c ≤ μ) {x : L} (hx : x ∈ f.eigenspace μ) :
      x ∈ F k :=
    (le_iSup (fun ν : {ν : ℝ // (k : ℝ) * δ + c ≤ ν} => f.eigenspace ν.val) ⟨μ, hμ⟩) hx
  refine ⟨F, N, ?_, ?_, ?_⟩
  · rw [eq_top_iff, ← hH]
    refine iSup_le fun μ => ?_
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact zero_mem _
    · have hE : f.eigenspace μ ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨x, hx, hx0⟩
      have hcμ : c ≤ μ := hc (Module.End.hasEigenvalue_iff.mpr hE)
      exact hmemF 0 (by simpa using hcμ) hx
  · intro k y hy x hx
    refine Submodule.iSup_induction _ (motive := fun y => ⁅y, x⁆ ∈ F (k + 1)) hy ?_
      (by rw [zero_lie]; exact zero_mem _) fun a a' ha ha' => by
        rw [add_lie]; exact add_mem ha ha'
    intro μ y hyμ
    refine Submodule.iSup_induction _ (motive := fun x => ⁅y, x⁆ ∈ F (k + 1)) hx ?_
      (by rw [lie_zero]; exact zero_mem _) fun a a' ha ha' => by
        rw [lie_add]; exact add_mem ha ha'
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
    have h1 : μ.val ≤ b := hb (Module.End.hasEigenvalue_iff.mpr hE)
    have h2 := μ.2
    linarith

end Eigenspaces

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

/-- **`ad 𝔫_ℂ` is nilpotent on `𝔤_ℂ`**, in the form of a filtration of `𝔤_ℂ` from `𝔤_ℂ` down
to `0` that bracketing with `𝔫_ℂ` lowers by one step. -/
theorem exists_complexLieAlgebra_filtration (P : ParabolicPair R) :
    ∃ (F : ℕ → Submodule ℂ R.complexLieAlgebra) (N : ℕ), F 0 = ⊤ ∧
      (∀ k, ∀ y ∈ P.complexNilradical, ∀ x ∈ F k, ⁅y, x⁆ ∈ F (k + 1)) ∧ F N = ⊥ := by
  obtain ⟨F, N, h0, hstep, hN⟩ := exists_eigenspace_filtration_of_iSup_eq_top
    (L := R.lieAlgebra) P.regularLie
    (R.iSup_eigenspace_ad_eq_top (R.mem_pSpace.mpr P.dagger_regular))
  have hn (y : R.lieAlgebra) (hy : (y : 𝔸) ∈ P.nilradical) :
      y ∈ ⨆ μ : {μ : ℝ // 0 < μ},
        (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ.val := by
    have h : y ∈ P.nilradical.comap R.lieAlgebra.toSubmodule.subtype := hy
    rw [P.nilradical_comap_eq_iwasawaNilpotentSpace] at h
    exact h
  refine ⟨fun k => (F k).baseChange ℂ, N, ?_, ?_, ?_⟩
  · show (F 0).baseChange ℂ = ⊤
    rw [h0, Submodule.baseChange_top]
  · rintro k y ⟨a, rfl⟩ x ⟨b, rfl⟩
    induction a using TensorProduct.inductionOn with
    | tmul c y' =>
      induction b using TensorProduct.inductionOn with
      | tmul d x' =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
          LieAlgebra.ExtendScalars.bracket_tmul]
        exact Submodule.tmul_mem_baseChange_of_mem _ (hstep k _ (hn _ y'.2) _ x'.2)
      | add b₁ b₂ h₁ h₂ =>
        rw [map_add]
        convert add_mem h₁ h₂ using 1
        exact lie_add (L := R.complexLieAlgebra) (M := R.complexLieAlgebra) _ _ _
    | add a₁ a₂ h₁ h₂ =>
      rw [map_add]
      convert add_mem h₁ h₂ using 1
      exact add_lie (L := R.complexLieAlgebra) (M := R.complexLieAlgebra) _ _ _
  · show (F N).baseChange ℂ = ⊥
    rw [hN, Submodule.baseChange_bot]

end ParabolicPair

namespace GKModule

theorem nilradicalPower_succ_le (P : ParabolicPair R) (X : GKModule.{u, v, w} R) :
    ∀ k : ℕ, X.nilradicalPower P (k + 1) ≤ X.nilradicalPower P k
  | 0 => le_top
  | k + 1 => by
    rw [nilradicalPower_succ, nilradicalPower_succ P X k]
    refine Submodule.span_mono ?_
    rintro x ⟨Y, hY, z, hz, rfl⟩
    exact ⟨Y, hY, z, nilradicalPower_succ_le P X k hz, rfl⟩

/-- The subspaces `𝔫^k X` decrease with `k`. -/
theorem nilradicalPower_antitone (P : ParabolicPair R) (X : GKModule.{u, v, w} R) :
    Antitone (X.nilradicalPower P) :=
  antitone_nat_of_succ_le (nilradicalPower_succ_le P X)

theorem lieAction_mem_nilradicalPower_succ (P : ParabolicPair R) (X : GKModule.{u, v, w} R)
    {k : ℕ} {Y : R.complexLieAlgebra} (hY : Y ∈ P.complexNilradical) {z : X.Space}
    (hz : z ∈ X.nilradicalPower P k) : X.lieAction Y z ∈ X.nilradicalPower P (k + 1) := by
  rw [nilradicalPower_succ]
  exact Submodule.subset_span ⟨Y, hY, z, hz, rfl⟩

/-- `π(Y)` for `Y` in the `(p - i)`-th step of a filtration as in
`ParabolicPair.exists_complexLieAlgebra_filtration` maps `𝔫^{j+i} X` into `𝔫^j X`. -/
theorem lieAction_mem_nilradicalPower_of_filtration (P : ParabolicPair R)
    (X : GKModule.{u, v, w} R) (F : ℕ → Submodule ℂ R.complexLieAlgebra) (p : ℕ)
    (h0 : F 0 = ⊤) (hstep : ∀ k, ∀ y ∈ P.complexNilradical, ∀ x ∈ F k, ⁅y, x⁆ ∈ F (k + 1))
    (hp : F p = ⊥) :
    ∀ i j : ℕ, ∀ Y ∈ F (p - i), ∀ x ∈ X.nilradicalPower P (j + i),
      X.lieAction Y x ∈ X.nilradicalPower P j := by
  intro i
  induction i with
  | zero =>
    intro j Y hY x _
    rw [Nat.sub_zero, hp, Submodule.mem_bot] at hY
    rw [hY, map_zero, LinearMap.zero_apply]
    exact zero_mem _
  | succ i ih =>
    intro j
    induction j with
    | zero => intro Y _ x _; exact Submodule.mem_top
    | succ j ihj =>
      intro Y hY x hx
      have hx' : x ∈ X.nilradicalPower P ((j + 1 + i) + 1) := by
        rwa [show j + 1 + (i + 1) = (j + 1 + i) + 1 by omega] at hx
      rw [nilradicalPower_succ] at hx'
      clear hx
      induction hx' using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨y, hy, z, hz, rfl⟩ := hv
        have hcomm : X.lieAction ⁅Y, y⁆ z =
            X.lieAction Y (X.lieAction y z) - X.lieAction y (X.lieAction Y z) := by
          rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
            Module.End.mul_apply]
        rw [show X.lieAction Y (X.lieAction y z) =
            X.lieAction y (X.lieAction Y z) + X.lieAction ⁅Y, y⁆ z by rw [hcomm]; abel]
        refine add_mem ?_ ?_
        · have hz' : z ∈ X.nilradicalPower P (j + (i + 1)) := by
            rwa [show j + (i + 1) = j + 1 + i by omega]
          exact lieAction_mem_nilradicalPower_succ P X hy (ihj Y hY z hz')
        · have hYy : ⁅Y, y⁆ ∈ F (p - i) := by
            rcases Nat.lt_or_ge i p with hip | hip
            · have h := hstep (p - (i + 1)) y hy Y hY
              rw [show p - (i + 1) + 1 = p - i by omega] at h
              rw [← lie_skew]
              exact neg_mem h
            · rw [show p - i = 0 by omega, h0]
              exact Submodule.mem_top
          exact ih (j + 1) ⁅Y, y⁆ hYy z hz
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- **`π(Y) 𝔫^{j+p} X ⊆ 𝔫^j X`** for a `p` independent of `Y ∈ 𝔤_ℂ` and `j`. -/
theorem exists_lieAction_mem_nilradicalPower (P : ParabolicPair R)
    (X : GKModule.{u, v, w} R) :
    ∃ p : ℕ, ∀ (Y : R.complexLieAlgebra) (j : ℕ), ∀ x ∈ X.nilradicalPower P (j + p),
      X.lieAction Y x ∈ X.nilradicalPower P j := by
  obtain ⟨F, p, h0, hstep, hp⟩ := P.exists_complexLieAlgebra_filtration
  refine ⟨p, fun Y j x hx => ?_⟩
  refine lieAction_mem_nilradicalPower_of_filtration P X F p h0 hstep hp p j Y ?_ x hx
  rw [Nat.sub_self, h0]
  exact Submodule.mem_top

/-- A linear form lies in the Jacquet module exactly when it vanishes on some `𝔫^k X`. -/
theorem mem_jacquetModule_iff (P : ParabolicPair R) (X : GKModule.{u, v, w} R)
    (l : Module.Dual ℂ X.Space) :
    l ∈ X.jacquetModule P ↔ ∃ k : ℕ, ∀ x ∈ X.nilradicalPower P k, l x = 0 := by
  have hmono : Monotone fun k : ℕ => (X.nilradicalPower P k).dualAnnihilator :=
    fun k k' hkk' => Submodule.dualAnnihilator_anti (nilradicalPower_antitone P X hkk')
  rw [jacquetModule, Submodule.mem_iSup_of_directed _ hmono.directed_le]
  simp only [Submodule.mem_dualAnnihilator]

/-- **The Jacquet module `X^*[𝔫]` is stable under the transposes of the operators `π(Y)`**,
`Y ∈ 𝔤_ℂ` (Wallach 1988, Lemma 4.1.4, first assertion, printed p. 110). -/
theorem isLieStableDual_jacquetModule (P : ParabolicPair R) (X : GKModule.{u, v, w} R) :
    X.IsLieStableDual (X.jacquetModule P) := by
  obtain ⟨p, hp⟩ := exists_lieAction_mem_nilradicalPower P X
  intro Y l hl
  obtain ⟨k, hk⟩ := (mem_jacquetModule_iff P X l).mp hl
  refine (mem_jacquetModule_iff P X _).mpr ⟨k + p, fun x hx => ?_⟩
  rw [LinearMap.comp_apply]
  exact hk _ (hp Y k x hx)

end GKModule

end Langlands.RealReductive
