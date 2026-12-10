import Langlands.Representation.Archimedean.CoverCompactLeftWords
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Left derivative seminorms on smooth compact sections

Summing the supremum norms of the basis word derivatives up to a given
length gives an increasing family of seminorms.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Langlands.RealReductive

/-- Words in `d` directions of length at most `m`. -/
def compactBasisWords (d : ℕ) : ℕ → Finset (List (Fin d))
  | 0 => {[]}
  | m + 1 => compactBasisWords d m ∪
      (Finset.univ.product (compactBasisWords d m)).image (fun iw => iw.1 :: iw.2)

@[simp] theorem mem_compactBasisWords {d m : ℕ} {w : List (Fin d)} :
    w ∈ compactBasisWords d m ↔ w.length ≤ m := by
  induction m generalizing w with
  | zero => simp [compactBasisWords]
  | succ m ih =>
    rw [compactBasisWords, Finset.mem_union, ih]
    constructor
    · rintro (hw | hw)
      · exact hw.step
      · obtain ⟨⟨i, v⟩, hv, rfl⟩ := Finset.mem_image.mp hw
        exact Nat.succ_le_succ (ih.mp (Finset.mem_product.mp hv).2)
    · intro hw
      cases w with
      | nil => exact Or.inl (Nat.zero_le m)
      | cons i v =>
        exact Or.inr (Finset.mem_image.mpr
          ⟨(i, v), Finset.mem_product.mpr ⟨Finset.mem_univ _, ih.mpr (Nat.le_of_succ_le_succ hw)⟩,
            rfl⟩)

namespace ParabolicPair

open Langlands.Analysis Multiplicative

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] (p : E →* G)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (σ : P.coverM p →* (V →L[ℂ] V))

local notation "K" => R.coverMaximalCompact p
local notation "𝔨" => R.realKAlgebra
local notation "γ" => R.compactOneParameter p

/-- The underlying continuous map of a smooth compact section. -/
def compactSmoothToContinuousMap : P.compactSmooth p σ →ₗ[ℂ] C(K, V) where
  toFun u := ⟨u.val, by
    obtain ⟨D, hD, hcont, _⟩ := u.property.1
    simpa only [hD] using hcont []⟩
  map_add' u v := ContinuousMap.ext fun _ => rfl
  map_smul' c u := ContinuousMap.ext fun _ => rfl

@[simp] theorem compactSmoothToContinuousMap_apply (u : P.compactSmooth p σ) (k : K) :
    P.compactSmoothToContinuousMap p σ u k = u.val k := rfl

variable [IsTopologicalGroup E] (hp : IsFiniteCentralCover p)
  [CompactSpace (R.coverMaximalCompact p)] [CompleteSpace V]
include hp

/-- Left word differentiation as a linear map on smooth compact sections. -/
def compactSmoothLeftWord (w : List 𝔨) : P.compactSmooth p σ →ₗ[ℂ] C(K, V) where
  toFun u := R.coverCompactLeftWordDerivative p w (P.compactSmoothToContinuousMap p σ u)
  map_add' u v := by
    change R.coverCompactLeftWordDerivative p w (P.compactSmoothToContinuousMap p σ (u + v)) = _
    rw [map_add]
    exact R.coverCompactLeftWordDerivative_add p hp _ _ u.property.1 v.property.1 w
  map_smul' c u := by
    change R.coverCompactLeftWordDerivative p w (P.compactSmoothToContinuousMap p σ (c • u)) = _
    rw [map_smul]
    exact R.coverCompactLeftWordDerivative_smul p hp c _ u.property.1 w

@[simp] theorem compactSmoothLeftWord_apply (w : List 𝔨) (u : P.compactSmooth p σ) :
    P.compactSmoothLeftWord p σ hp w u =
      R.coverCompactLeftWordDerivative p w (P.compactSmoothToContinuousMap p σ u) := rfl

/-- Every left word derivative of a smooth compact section is a smooth compact section. -/
theorem compactSmoothLeftWord_mem (w : List 𝔨) (u : P.compactSmooth p σ) :
    ((P.compactSmoothLeftWord p σ hp w u : C(K, V)) : K → V) ∈ P.compactSmooth p σ := by
  let F := P.compactSmoothToContinuousMap p σ u
  have hF : IsSmoothAlong γ F := u.property.1
  change ((R.coverCompactLeftWordDerivative p w F : C(K, V)) : K → V) ∈ P.compactSmooth p σ
  refine ⟨(R.coverCompactLeftWordDerivative_properties p hp F hF w).1, ?_⟩
  induction w with
  | nil => exact u.property.2
  | cons X w ih =>
    intro k m hk hm
    let mK : K := ⟨m, hk⟩
    let A : V →L[ℝ] V := (σ (⟨m, hm⟩ : P.coverM p)⁻¹).restrictScalars ℝ
    let v := R.coverCompactLeftWordDerivative p w F
    let dv := R.coverCompactLeftWordDerivative p (X :: w) F
    have hd := (R.coverCompactLeftWordDerivative_properties p hp F hF w).2 X
    have hl := (ContinuousMap.evalCLM ℝ (k * mK)).hasFDerivAt.comp_hasDerivAt 0 hd
    have hr := (A.comp (ContinuousMap.evalCLM ℝ k)).hasFDerivAt.comp_hasDerivAt 0 hd
    change HasDerivAt (fun t : ℝ => v (γ X (ofAdd t) * (k * mK))) (dv (k * mK)) 0 at hl
    change HasDerivAt (fun t : ℝ => A (v (γ X (ofAdd t) * k))) (A (dv k)) 0 at hr
    have he (t : ℝ) : v (γ X (ofAdd t) * (k * mK)) = A (v (γ X (ofAdd t) * k)) := by
      rw [← mul_assoc]
      exact ih (γ X (ofAdd t) * k) m hk hm
    exact hl.deriv.symm.trans ((congrArg (fun f : ℝ → V => deriv f 0) (funext he)).trans hr.deriv)

/-- The sum of the supremum norms of the left basis derivatives of order at most `m`. -/
def compactSmoothLeftSeminorm (hcover : IsFiniteCentralCover p) {d : ℕ}
    (basis : Module.Basis (Fin d) ℝ 𝔨) (m : ℕ) : Seminorm ℂ (P.compactSmooth p σ) :=
  ∑ w ∈ compactBasisWords d m, (normSeminorm ℂ (C(K, V))).comp
    (P.compactSmoothLeftWord p σ hcover (w.map basis))

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ R.realKAlgebra)

theorem compactSmoothLeftSeminorm_apply (m : ℕ) (u : P.compactSmooth p σ) :
    P.compactSmoothLeftSeminorm p σ hp b m u =
      ∑ w ∈ compactBasisWords d m, ‖P.compactSmoothLeftWord p σ hp (w.map b) u‖ := by
  unfold compactSmoothLeftSeminorm
  induction compactBasisWords d m using Finset.induction_on with
  | empty => simp
  | insert w s hw ih =>
    rw [Finset.sum_insert hw, Finset.sum_insert hw, add_apply, ih]
    rfl

/-- Increasing the order only adds nonnegative terms to the seminorm. -/
theorem compactSmoothLeftSeminorm_mono :
    Monotone (P.compactSmoothLeftSeminorm p σ hp b) := by
  intro m n hmn u
  rw [compactSmoothLeftSeminorm_apply, compactSmoothLeftSeminorm_apply]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro w hw
    exact mem_compactBasisWords.mpr ((mem_compactBasisWords.mp hw).trans hmn)
  · exact fun _ _ _ => norm_nonneg _

end ParabolicPair
end Langlands.RealReductive
