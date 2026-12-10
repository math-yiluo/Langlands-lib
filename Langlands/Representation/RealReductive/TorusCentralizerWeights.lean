import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Langlands.Representation.RealReductive.SplitComponentWeightCharacters
import Mathlib.LinearAlgebra.Projection

/-! # Commutator weights for the centralizer projection -/

noncomputable section

set_option autoImplicit false

open Set Module Langlands.Shimura NormedSpace

namespace Langlands.RealReductive.TorusCentralizer

universe u

section Weights

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- The sum of the eigenspaces of `D` with weights in `s`. -/
def weights (D : Module.End ℝ V) (s : Set ℝ) : Submodule ℝ V :=
  ⨆ μ : s, D.eigenspace μ.val

theorem eigenspace_le_weights {D : Module.End ℝ V} {s : Set ℝ} {μ : ℝ} (hμ : μ ∈ s) :
    D.eigenspace μ ≤ weights D s :=
  le_iSup (fun ν : s => D.eigenspace ν.val) ⟨μ, hμ⟩

theorem weights_mono (D : Module.End ℝ V) {s t : Set ℝ} (h : s ⊆ t) :
    weights D s ≤ weights D t :=
  iSup_le fun μ => eigenspace_le_weights (h μ.property)

theorem weights_union (D : Module.End ℝ V) (s t : Set ℝ) :
    weights D (s ∪ t) = weights D s ⊔ weights D t := by
  refine le_antisymm (iSup_le fun μ => ?_) (sup_le (weights_mono D subset_union_left)
    (weights_mono D subset_union_right))
  rcases μ.property with h | h
  · exact (eigenspace_le_weights h).trans le_sup_left
  · exact (eigenspace_le_weights h).trans le_sup_right

theorem weights_singleton (D : Module.End ℝ V) (μ : ℝ) :
    weights D {μ} = D.eigenspace μ := by
  refine le_antisymm (iSup_le fun ν => ?_) (eigenspace_le_weights (mem_singleton μ))
  rw [mem_singleton_iff.mp ν.property]

theorem weights_nonneg (D : Module.End ℝ V) :
    weights D (Ici 0) = D.eigenspace 0 ⊔ weights D (Ioi 0) := by
  have h : Ici (0 : ℝ) = {0} ∪ Ioi 0 := by
    ext x
    simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi]
    exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
  rw [h, weights_union, weights_singleton]

theorem isCompl_weights (D : Module.End ℝ V) (hD : (⨆ μ : ℝ, D.eigenspace μ) = ⊤)
    {s t : Set ℝ} (hd : Disjoint s t) (hu : s ∪ t = univ) :
    IsCompl (weights D s) (weights D t) := by
  refine ⟨?_, codisjoint_iff.mpr ?_⟩
  · simpa only [weights, iSup_subtype''] using D.eigenspaces_iSupIndep.disjoint_biSup_biSup hd
  · rw [← weights_union, hu]
    exact top_unique (hD ▸ iSup_le fun μ => eigenspace_le_weights (mem_univ μ))

theorem map_weights_restrict_le (D : Module.End ℝ V) {L : Submodule ℝ V}
    (hL : ∀ x ∈ L, D x ∈ L) (s : Set ℝ) :
    (weights (D.restrict hL) s).map L.subtype ≤ weights D s := by
  rw [weights, Submodule.map_iSup]
  refine iSup_le fun μ => (D.eigenspace_restrict_le_eigenspace hL μ.val).trans ?_
  exact eigenspace_le_weights μ.property

end Weights

section Commutator

variable {A : Type u} [Ring A] [Algebra ℝ A]

/-- The linear operator `a ↦ X a - a X`. -/
def commutator (X : A) : Module.End ℝ A :=
  LinearMap.mulLeft ℝ X - LinearMap.mulRight ℝ X

@[simp] theorem commutator_apply (X a : A) : commutator X a = X * a - a * X := rfl

theorem mem_eigenspace_zero_iff (X a : A) :
    a ∈ (commutator X).eigenspace 0 ↔ Commute a X := by
  simp [sub_eq_zero, commute_iff_eq, eq_comm]

private theorem eigenspace_mul {X a b : A} {μ ν : ℝ}
    (ha : a ∈ (commutator X).eigenspace μ) (hb : b ∈ (commutator X).eigenspace ν) :
    a * b ∈ (commutator X).eigenspace (μ + ν) := by
  rw [Module.End.mem_eigenspace_iff, commutator_apply] at ha hb ⊢
  calc
    X * (a * b) - (a * b) * X = (X * a - a * X) * b + a * (X * b - b * X) := by
      noncomm_ring
    _ = (μ + ν) • (a * b) := by rw [ha, hb, smul_mul_assoc, mul_smul_comm, add_smul]

/-- Multiplication adds commutator weights. -/
theorem weights_mul {X a b : A} {s t r : Set ℝ}
    (h : ∀ μ ∈ s, ∀ ν ∈ t, μ + ν ∈ r)
    (ha : a ∈ weights (commutator X) s) (hb : b ∈ weights (commutator X) t) :
    a * b ∈ weights (commutator X) r := by
  refine Submodule.iSup_induction (motive := fun a => a * b ∈ weights (commutator X) r)
    _ ha (fun μ a ha => ?_) (by simp) (fun a a' h₁ h₂ => by rw [add_mul]; exact add_mem h₁ h₂)
  refine Submodule.iSup_induction (motive := fun b => a * b ∈ weights (commutator X) r)
    _ hb (fun ν b hb => ?_) (by simp) (fun b b' h₁ h₂ => by rw [mul_add]; exact add_mem h₁ h₂)
  exact eigenspace_le_weights (h μ.val μ.property ν.val ν.property) (eigenspace_mul ha hb)

theorem weights_mul_zero {X a b : A} {s : Set ℝ}
    (ha : a ∈ weights (commutator X) s) (hb : b ∈ (commutator X).eigenspace 0) :
    a * b ∈ weights (commutator X) s := by
  refine weights_mul (t := {0}) (fun μ hμ ν hν => ?_) ha (by rwa [weights_singleton])
  simpa only [mem_singleton_iff.mp hν, add_zero] using hμ

variable [FiniteDimensional ℝ A]

/-- A fixed element of a positive involution has real commutator eigenspaces that span
the ambient algebra and every invariant subspace. -/
theorem commutator_eigenspaces_span (σ : AlgebraInvolution ℝ A) (hσ : σ.IsPositive)
    {X : A} (hX : σ X = X) {L : Submodule ℝ A}
    (hL : ∀ x ∈ L, commutator X x ∈ L) :
    (⨆ μ : ℝ, (commutator X).eigenspace μ) = ⊤ ∧
      (⨆ μ : ℝ, Module.End.eigenspace ((commutator X).restrict hL) μ) = ⊤ := by
  let core := traceInnerProductCore σ hσ
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ A)
  have hs : (commutator X).IsSymmetric := by
    intro a b
    change involutionTraceForm σ (X * a - a * X) b =
      involutionTraceForm σ a (X * b - b * X)
    simp only [map_sub, LinearMap.sub_apply]
    rw [involutionTraceForm_mul_left, involutionTraceForm_mul_right, hX]
  exact ⟨Submodule.orthogonal_eq_bot_iff.mp hs.orthogonalComplement_iSup_eigenspaces_eq_bot,
    Submodule.orthogonal_eq_bot_iff.mp
      (hs.restrict_invariant hL).orthogonalComplement_iSup_eigenspaces_eq_bot⟩

end Commutator

section Exponential

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

/-- The exponential of a strictly negative-weight element is one plus a strictly
negative-weight element. -/
theorem exp_sub_one_mem_negative {X a : A} (ha : a ∈ weights (commutator X) (Iio 0)) :
    exp a - 1 ∈ weights (commutator X) (Iio 0) := by
  let N := weights (commutator X) (Iio 0)
  have hpow (n : ℕ) : a ^ (n + 1) ∈ N := by
    induction n with
    | zero => simpa only [zero_add, pow_one] using ha
    | succ n ih =>
      rw [pow_succ]
      exact weights_mul (s := Iio 0) (t := Iio 0) (r := Iio 0)
        (fun _ hμ _ hν => by
          simp only [mem_Iio] at hμ hν ⊢
          exact add_neg hμ hν) ih ha
  rw [← (exp_series_hasSum_exp' (𝕂 := ℝ) a).tsum_eq,
    (expSeries_summable' (𝕂 := ℝ) a).tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left]
  exact tsum_mem N.closed_of_finiteDimensional fun n => N.smul_mem _ (hpow n)

/-- The nonnegative weights form a subalgebra. -/
def nonnegativeAlgebra (X : A) : Subalgebra ℝ A :=
  (weights (commutator X) (Ici 0)).toSubalgebra
    (eigenspace_le_weights (mem_Ici.mpr (le_refl (0 : ℝ)))
      ((mem_eigenspace_zero_iff X 1).mpr (Commute.one_left X)))
    (fun _ _ ha hb => weights_mul (s := Ici 0) (t := Ici 0) (r := Ici 0)
      (fun _ hμ _ hν => mem_Ici.mpr (add_nonneg (mem_Ici.mp hμ) (mem_Ici.mp hν))) ha hb)

/-- On the nonnegative weights, projection onto the zero weight is an algebra homomorphism. -/
def zeroWeightHom {X : A}
    (h : IsCompl ((commutator X).eigenspace 0) (weights (commutator X) ({0}ᶜ : Set ℝ))) :
    nonnegativeAlgebra X →ₐ[ℝ] A := by
  let P := Submodule.projection _ _ h
  have h₀ {a : A} (ha : a ∈ (commutator X).eigenspace 0) : P a = a :=
    Submodule.projection_apply_of_mem_left h ha
  have hpos {a : A} (ha : a ∈ weights (commutator X) (Ioi 0)) : P a = 0 :=
    (Submodule.projection_apply_eq_zero_iff h).mpr
      (weights_mono _ (fun _ hμ => by simpa using (ne_of_gt hμ)) ha)
  have hsplit (a : nonnegativeAlgebra X) :
      (a : A) ∈ (commutator X).eigenspace 0 ⊔ weights (commutator X) (Ioi 0) := by
    rw [← weights_nonneg]
    exact a.property
  refine {
    toFun := fun a => P a
    map_zero' := map_zero P
    map_add' := fun _ _ => map_add P _ _
    map_one' := h₀ ((mem_eigenspace_zero_iff X 1).mpr (Commute.one_left X))
    commutes' := fun r => h₀ ((mem_eigenspace_zero_iff X _).mpr (Algebra.commutes r X))
    map_mul' := ?_ }
  intro a b
  change P ((a : A) * (b : A)) = P a * P b
  obtain ⟨a₀, ha₀, ap, hap, ha⟩ := Submodule.mem_sup.mp (hsplit a)
  obtain ⟨b₀, hb₀, bp, hbp, hb⟩ := Submodule.mem_sup.mp (hsplit b)
  have h₀₀ : a₀ * b₀ ∈ (commutator X).eigenspace 0 := by
    simpa only [add_zero] using eigenspace_mul ha₀ hb₀
  have hzeropos : a₀ * bp ∈ weights (commutator X) (Ioi 0) := by
    refine weights_mul (s := {0}) (fun μ hμ ν hν => ?_) (by rwa [weights_singleton]) hbp
    simpa only [mem_singleton_iff.mp hμ, zero_add] using hν
  have hposzero := weights_mul_zero hap hb₀
  have hpospos : ap * bp ∈ weights (commutator X) (Ioi 0) :=
    weights_mul (s := Ioi 0) (t := Ioi 0) (r := Ioi 0)
      (fun _ hμ _ hν => mem_Ioi.mpr (add_pos (mem_Ioi.mp hμ) (mem_Ioi.mp hν))) hap hbp
  rw [← ha, ← hb, add_mul, mul_add, mul_add]
  simp only [map_add, h₀ ha₀, h₀ hb₀, h₀ h₀₀, hpos hap, hpos hbp, hpos hzeropos,
    hpos hposzero, hpos hpospos, add_zero]

omit [CompleteSpace A] in
theorem exp_nonnegative_and_project {X b : A}
    (h : IsCompl ((commutator X).eigenspace 0) (weights (commutator X) ({0}ᶜ : Set ℝ)))
    (hb : b ∈ weights (commutator X) (Ici 0)) :
    exp b ∈ weights (commutator X) (Ici 0) ∧
      Submodule.projection _ _ h (exp b) = exp (Submodule.projection _ _ h b) := by
  let B := nonnegativeAlgebra X
  let y : B := ⟨b, hb⟩
  let : CompleteSpace B := FiniteDimensional.complete ℝ B
  let : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ B
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hsub : ((exp y : B) : A) = exp b := map_exp B.val continuous_subtype_val y
  have hproj := map_exp (zeroWeightHom h)
    (zeroWeightHom h).toLinearMap.continuous_of_finiteDimensional y
  refine ⟨hsub ▸ (exp y : B).property, ?_⟩
  change Submodule.projection _ _ h ((exp y : B) : A) =
    exp (Submodule.projection _ _ h b) at hproj
  rwa [hsub] at hproj

end Exponential

end Langlands.RealReductive.TorusCentralizer
