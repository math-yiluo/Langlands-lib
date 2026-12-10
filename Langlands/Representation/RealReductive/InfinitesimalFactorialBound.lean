import Langlands.Representation.RealReductive.CasimirElement
import Langlands.Representation.RealReductive.EnvelopingCenterLaplacian
import Langlands.Representation.RealReductive.KFiniteLaplacian
import Langlands.Analysis.LocallyFiniteSymmetric
import Langlands.Analysis.SkewFamilyGrowth

/-!
# Factorial growth of iterated Lie derivatives in an infinitesimally unitary module

Let `(ρ, π)` be an admissible `(𝔤_ℂ, K)`-module on a complex inner product space `E` for which
every `π(1 ⊗ X)`, `X ∈ 𝔤`, is skew-adjoint. For a basis `Y` of `𝔤` that is orthonormal for the
trace form and adapted to `𝔤 = 𝔨₀ ⊕ 𝔭` (`IsAdapted`), the operators `D_a = π(1 ⊗ Y_a)` satisfy
the hypotheses `Langlands.Analysis.SkewFamilyGrowth.Hyp` of the abstract growth estimate
(`hyp`). Hence there is a constant `c` such that for every `v` there is `C` with
`‖π(1 ⊗ Y_{a₀}) ⋯ π(1 ⊗ Y_{a_{n-1}}) v‖ ≤ C cⁿ n!` for all words (`exists_word_bound`). This
extends the estimate of Wallach, *Real Reductive Groups I*, Lemma 6.A.4.1 (printed pp. 220–221),
which assumes that the Casimir operator acts by a scalar and bounds powers `Xⁿ` of one `X ∈ 𝔤`.
In the abstract estimate the compact Casimir controls the growth of spectral support, and the
Casimir operator of `𝔤`, which commutes with every `π(1 ⊗ Y_a)`, gives the lower spectral bound
on the word orbit of each vector.

The compact part of the basis is its `𝔨₀`-part (weight `kWeight s a = (1 - s a)/2`). Local
finiteness under `𝔨₀` comes from `K`-finiteness. Local finiteness of the Casimir operator
`casimirOp Y s π = ∑ₐ sₐ π(1 ⊗ Yₐ)²` comes from admissibility through a polynomial relation on
the `K`-intertwiners. That the Casimir operator commutes with `𝔤` comes from the Casimir element
lying in the center of the enveloping algebra.
-/

noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace TensorProduct Nat ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

namespace Langlands.RealReductive

namespace InfinitesimalBound

open RealReductiveGroup Langlands.Analysis.LocallyFiniteSymmetric

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-! ### The Cartan decomposition and `K` -/

/-- `Ad(k)` preserves `𝔭 = R.pSpace` for `k ∈ K`. -/
theorem maximalCompactAdjoint_mem_pSpace (k : R.maximalCompact) {X : R.lieAlgebra}
    (hX : X ∈ R.pSpace) : R.maximalCompactAdjoint k X ∈ R.pSpace := by
  rw [mem_pSpace] at hX ⊢
  have hk : R.dagger ((R.toUnits k : 𝔸ˣ) : 𝔸) * ((R.toUnits k : 𝔸ˣ) : 𝔸) = 1 :=
    (R.mem_maximalCompact_iff_dagger_mul_self k).mp k.2
  rw [coe_maximalCompactAdjoint]
  set u := R.toUnits k
  have h₁ : R.dagger (u : 𝔸) = ((u⁻¹ : 𝔸ˣ) : 𝔸) := by
    calc R.dagger (u : 𝔸) = R.dagger (u : 𝔸) * ((u : 𝔸) * ((u⁻¹ : 𝔸ˣ) : 𝔸)) := by
          rw [u.mul_inv, mul_one]
      _ = ((u⁻¹ : 𝔸ˣ) : 𝔸) := by rw [← mul_assoc, hk, one_mul]
  have h₂ : R.dagger ((u⁻¹ : 𝔸ˣ) : 𝔸) = u := by
    rw [← h₁, R.dagger.apply_apply]
  rw [R.dagger.apply_mul, R.dagger.apply_mul, h₁, h₂, hX]
  noncomm_ring

/-- `[𝔨₀, 𝔭] ⊆ 𝔭`. -/
theorem lie_mem_pSpace {W X : R.lieAlgebra} (hW : W ∈ R.realKAlgebra) (hX : X ∈ R.pSpace) :
    ⁅W, X⁆ ∈ R.pSpace := by
  rw [mem_pSpace] at hX ⊢
  rw [mem_realKAlgebra] at hW
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  change R.dagger.linear ((W : 𝔸) * X - X * W) = _
  rw [map_sub]
  change R.dagger ((W : 𝔸) * X) - R.dagger ((X : 𝔸) * W) = _
  rw [R.dagger.apply_mul, R.dagger.apply_mul, hW, hX]
  noncomm_ring

/-- `[𝔨₀, 𝔨₀] ⊆ 𝔨₀`. -/
theorem lie_mem_realKAlgebra {W X : R.lieAlgebra} (hW : W ∈ R.realKAlgebra)
    (hX : X ∈ R.realKAlgebra) : ⁅W, X⁆ ∈ R.realKAlgebra :=
  R.realKAlgebra.lie_mem hW hX

variable {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}

/-- A basis of `𝔤` orthonormal for `lieTraceForm` and adapted to `𝔤 = 𝔨₀ ⊕ 𝔭`, with signs
`s a = 1` on `𝔭` and `s a = -1` on `𝔨₀`. -/
structure IsAdapted (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (s : Fin N → ℝ) : Prop where
  orthonormal : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0
  adapted : ∀ a, (s a = 1 ∧ Y a ∈ R.pSpace) ∨ (s a = -1 ∧ Y a ∈ R.realKAlgebra)

theorem IsAdapted.exists : ∃ (N : ℕ) (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (s : Fin N → ℝ), IsAdapted Y s := by
  obtain ⟨N, Y, s, h1, h2⟩ := R.exists_adapted_orthonormal_basis
  exact ⟨N, Y, s, h1, h2⟩

theorem IsAdapted.lieTraceForm_eq_zero (hY : IsAdapted Y s) {a : Fin N} {X : R.lieAlgebra}
    (hab : (s a = 1 ∧ X ∈ R.realKAlgebra) ∨ (s a = -1 ∧ X ∈ R.pSpace)) :
    R.lieTraceForm (Y a) X = 0 := by
  rcases hab with ⟨ha, hX⟩ | ⟨ha, hX⟩
  · rcases hY.adapted a with ⟨_, hYa⟩ | ⟨ha', _⟩
    · rw [R.lieTraceForm_comm]
      exact R.lieTraceForm_eq_zero_of_mem hX hYa
    · rw [ha] at ha'; norm_num at ha'
  · rcases hY.adapted a with ⟨ha', _⟩ | ⟨_, hYa⟩
    · rw [ha] at ha'; norm_num at ha'
    · exact R.lieTraceForm_eq_zero_of_mem hYa hX

theorem IsAdapted.sign (hY : IsAdapted Y s) (a : Fin N) : s a = 1 ∨ s a = -1 := by
  rcases hY.adapted a with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

/-- The matrix of `Ad(k)` is block diagonal: `⟨Y b, Ad(k) Y a⟩ = 0` if `s a ≠ s b`. -/
theorem IsAdapted.lieTraceForm_adjoint_eq_zero (hY : IsAdapted Y s) (k : R.maximalCompact)
    {a b : Fin N} (hab : s a ≠ s b) :
    R.lieTraceForm (Y b) (R.maximalCompactAdjoint k (Y a)) = 0 := by
  refine hY.lieTraceForm_eq_zero ?_
  rcases hY.adapted a with ⟨ha, hYa⟩ | ⟨ha, hYa⟩
  · rcases hY.sign b with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · exact Or.inr ⟨hb, maximalCompactAdjoint_mem_pSpace k hYa⟩
  · rcases hY.sign b with hb | hb
    · exact Or.inl ⟨hb, maximalCompactAdjoint_mem_realKAlgebra R k hYa⟩
    · exact absurd (ha.trans hb.symm) hab

/-! ### Sums of squares of operators -/

/-- Weighted version of `sum_mul_self_orthogonal`. -/
theorem sum_smul_mul_self_orthogonal {A : Type*} [Ring A] [Algebra ℂ A] (D : Fin N → A)
    (ε : Fin N → ℂ) (o : Fin N → Fin N → ℂ)
    (ho : ∀ b c, ∑ a, ε a * (o b a * o c a) = if b = c then ε b else 0) :
    ∑ a, ε a • ((∑ b, o b a • D b) * (∑ c, o c a • D c)) = ∑ b, ε b • (D b * D b) := by
  have h1 : ∀ a, ε a • ((∑ b, o b a • D b) * (∑ c, o c a • D c)) =
      ∑ b, ∑ c, (ε a * (o b a * o c a)) • (D b * D c) := fun a => by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ho]
  simp [ite_smul]

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ R.maximalCompact E} {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E}

/-- `π(1 ⊗ [X, Z]) = [π(1 ⊗ X), π(1 ⊗ Z)]`. -/
theorem op_lie (X Z : R.lieAlgebra) :
    π ((1 : ℂ) ⊗ₜ[ℝ] ⁅X, Z⁆) =
      π ((1 : ℂ) ⊗ₜ[ℝ] X) * π ((1 : ℂ) ⊗ₜ[ℝ] Z) - π ((1 : ℂ) ⊗ₜ[ℝ] Z) * π ((1 : ℂ) ⊗ₜ[ℝ] X) := by
  rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie,
    LieAlgebra.ExtendScalars.bracket_tmul, mul_one]

/-- Expansion of `π(1 ⊗ X)` in an orthonormal basis. -/
theorem op_eq_sum (hY : IsAdapted Y s) (X : R.lieAlgebra) :
    π ((1 : ℂ) ⊗ₜ[ℝ] X) = ∑ j, ((R.lieTraceForm (Y j) X : ℝ) : ℂ) • π ((1 : ℂ) ⊗ₜ[ℝ] Y j) := by
  conv_lhs => rw [← Y.sum_repr X]
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [R.one_tmul_smul, map_smul, repr_eq_lieTraceForm hY.orthonormal]

variable (π Y s) in
/-- The Casimir operator `π(C) = ∑ₐ sₐ π(1 ⊗ Yₐ)²`. -/
def casimirOp : Module.End ℂ E :=
  ∑ a, (s a : ℂ) • (π ((1 : ℂ) ⊗ₜ[ℝ] Y a) * π ((1 : ℂ) ⊗ₜ[ℝ] Y a))

variable (π Y s) in
/-- The Casimir operator of `K`, `Ω = -∑_{Yₐ ∈ 𝔨₀} π(1 ⊗ Yₐ)²`, written with the weights
`(1 - sₐ)/2 ∈ {0, 1}`. -/
def kCasimirOp : Module.End ℂ E :=
  -∑ a, (((1 - s a) / 2 : ℝ) : ℂ) • (π ((1 : ℂ) ⊗ₜ[ℝ] Y a) * π ((1 : ℂ) ⊗ₜ[ℝ] Y a))

/-- `Δ = π(C) - 2Ω`. -/
theorem laplacian_eq :
    R.laplacian π Y = casimirOp Y s π - (2 : ℂ) • kCasimirOp Y s π := by
  rw [laplacian_eq_lift_casimir_add π Y s, lift_casimir, kCasimirOp, casimirOp, smul_neg,
    sub_neg_eq_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul]
  congr 1
  push_cast
  ring

/-- The Casimir operator commutes with `K`. -/
theorem casimirOp_commute (hY : IsAdapted Y s)
    (hK : ∀ (k : R.maximalCompact) (X : R.complexLieAlgebra) (v : E),
      ρ k (π X v) = π (R.pairAdjoint k X) (ρ k v)) (k : R.maximalCompact) (v : E) :
    ρ k (casimirOp Y s π v) = casimirOp Y s π (ρ k v) := by
  let D : Fin N → Module.End ℂ E := fun a => π ((1 : ℂ) ⊗ₜ[ℝ] Y a)
  let o : Fin N → Fin N → ℂ := fun b a =>
    ((R.lieTraceForm (Y b) (R.maximalCompactAdjoint k (Y a)) : ℝ) : ℂ)
  have hD : ∀ a, ρ k * D a = (∑ b, o b a • D b) * ρ k := fun a => by
    rw [← dπ_maximalCompactAdjoint_eq_sum π hY.orthonormal k a]
    ext x
    rw [Module.End.mul_apply, Module.End.mul_apply, hK, pairAdjoint_tmul]
  have hso : ∀ a b, (s a : ℂ) * o b a = (s b : ℂ) * o b a := fun a b => by
    by_cases hab : s a = s b
    · rw [hab]
    · simp only [o, hY.lieTraceForm_adjoint_eq_zero k hab, Complex.ofReal_zero, mul_zero]
  have ho : ∀ b c, ∑ a, (s a : ℂ) * (o b a * o c a) = if b = c then (s b : ℂ) else 0 :=
    fun b c => by
      have h := congrArg (fun r : ℝ => (r : ℂ))
        (sum_lieTraceForm_maximalCompactAdjoint hY.orthonormal k b c)
      simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h
      calc ∑ a, (s a : ℂ) * (o b a * o c a) = (s b : ℂ) * ∑ a, o b a * o c a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← mul_assoc, hso, mul_assoc]
        _ = _ := by
            simp only [o]
            rw [h]
            split_ifs <;> simp
  have hmain : ρ k * casimirOp Y s π = casimirOp Y s π * ρ k := by
    have h1 : casimirOp Y s π = ∑ a, (s a : ℂ) • (D a * D a) := rfl
    rw [h1, Finset.mul_sum, Finset.sum_mul]
    calc ∑ a, ρ k * ((s a : ℂ) • (D a * D a))
        = ∑ a, ((s a : ℂ) • ((∑ b, o b a • D b) * (∑ c, o c a • D c))) * ρ k := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hD, mul_assoc, hD, ← mul_assoc]
      _ = ∑ a, (s a : ℂ) • (D a * D a) * ρ k := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, sum_smul_mul_self_orthogonal D _ o ho]
  exact LinearMap.congr_fun hmain v

/-! ### The hypotheses of the abstract growth estimate -/

variable (Y) in
/-- The structure constants `A_{kba} = ⟨Y_b, [Y_k, Y_a]⟩` of `𝔤` in the basis `Y`. -/
def structConst (k b a : Fin N) : ℝ :=
  R.lieTraceForm (Y b) ⁅Y k, Y a⁆

variable (s) in
/-- The weight `(1 - sₐ)/2`: `1` on `𝔨₀`, `0` on `𝔭`. -/
def kWeight (a : Fin N) : ℝ :=
  (1 - s a) / 2

theorem IsAdapted.mem_realKAlgebra_of_kWeight (hY : IsAdapted Y s) {k : Fin N}
    (hk : kWeight s k = 1) : Y k ∈ R.realKAlgebra := by
  rcases hY.adapted k with ⟨h1, _⟩ | ⟨_, h2⟩
  · simp [kWeight, h1] at hk
  · exact h2

theorem IsAdapted.kWeight_eq (hY : IsAdapted Y s) (k : Fin N) :
    kWeight s k = 0 ∨ kWeight s k = 1 := by
  rcases hY.sign k with h | h
  · left; simp [kWeight, h]
  · right; simp [kWeight, h]

theorem IsAdapted.structConst_eq_zero (hY : IsAdapted Y s) {k : Fin N}
    (hk : Y k ∈ R.realKAlgebra) {a b : Fin N} (hab : s a ≠ s b) : structConst Y k b a = 0 := by
  unfold structConst
  refine hY.lieTraceForm_eq_zero ?_
  rcases hY.adapted a with ⟨ha, hYa⟩ | ⟨ha, hYa⟩
  · rcases hY.sign b with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · exact Or.inr ⟨hb, lie_mem_pSpace hk hYa⟩
  · rcases hY.sign b with hb | hb
    · exact Or.inl ⟨hb, lie_mem_realKAlgebra hk hYa⟩
    · exact absurd (ha.trans hb.symm) hab

theorem IsAdapted.structConst_antisymm (hY : IsAdapted Y s) {k : Fin N}
    (hk : Y k ∈ R.realKAlgebra) (a b : Fin N) : structConst Y k b a = -structConst Y k a b := by
  have hd := fun c => R.dagger_eq_smul_of_adapted hY.adapted c
  have h := sign_mul_lieTraceForm_antisymm (fun c => (hd c).1) (fun c => (hd c).2) (Y k) a b
  by_cases hab : s a = s b
  · unfold structConst
    rw [hab] at h
    rcases hY.sign b with hb | hb <;> rw [hb] at h <;> linarith
  · rw [hY.structConst_eq_zero hk hab, hY.structConst_eq_zero hk (Ne.symm hab), neg_zero]

open Langlands.Analysis.SkewFamilyGrowth in
theorem cOp_eq : cOp (fun a => π ((1 : ℂ) ⊗ₜ[ℝ] Y a)) (kWeight s) = casimirOp Y s π := by
  simp only [cOp, casimirOp, kWeight]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 * ((1 - s a) / 2) : ℝ) = s a by ring]

open Langlands.Analysis.SkewFamilyGrowth Langlands.Analysis.LocallyFiniteSymmetric in
/-- **An infinitesimally unitary admissible `(𝔤, K)`-module satisfies the hypotheses of the
abstract growth estimate** for `D_a = π(1 ⊗ Y_a)`. -/
theorem hyp (hGK : R.IsGKModule ρ π) (hadm : Langlands.Archimedean.IsAdmissibleGKModule ρ)
    (hskew : ∀ (X : R.lieAlgebra) (x y : E),
      ⟪π ((1 : ℂ) ⊗ₜ[ℝ] X) x, y⟫_ℂ = -⟪x, π ((1 : ℂ) ⊗ₜ[ℝ] X) y⟫_ℂ)
    (hY : IsAdapted Y s) :
    Hyp (fun a => π ((1 : ℂ) ⊗ₜ[ℝ] Y a)) (structConst Y) (kWeight s) where
  skew := fun a x y => hskew (Y a) x y
  comm := fun k a => by
    rw [← op_lie, op_eq_sum hY]
    rfl
  weight := hY.kWeight_eq
  skewA := fun k hk a b => hY.structConst_antisymm (hY.mem_realKAlgebra_of_kWeight hk) a b
  block := fun k hk a b hab => by
    refine hY.structConst_eq_zero (hY.mem_realKAlgebra_of_kWeight hk) fun h => hab ?_
    simp [kWeight, h]
  kfin := fun x => by
    obtain ⟨F, hF, hle, hK⟩ :=
      exists_finiteDimensional_stable_le hGK.1 (Submodule.span ℂ {x})
    refine ⟨F, hF, hle (Submodule.mem_span_singleton_self x), fun k hk y hy => ?_⟩
    exact dπ_mem_of_forall_mem hGK hK (hY.mem_realKAlgebra_of_kWeight hk) hy
  cfin := by
    rw [cOp_eq]
    refine isLocallyFinite_of_poly fun x => ?_
    exact exists_poly_annihilating_of_commute ρ hGK.2.1 hadm _
      (fun k v => casimirOp_commute hY hGK.2.2.2 k v) (hGK.1 x)
  ccomm := fun a => by
    rw [cOp_eq]
    have hd := fun c => R.dagger_eq_smul_of_adapted hY.adapted c
    have hC := casimir_mem_envelopingCenter hY.orthonormal (fun c => (hd c).1) (fun c => (hd c).2)
    have hc := (Subalgebra.mem_center_iff.mp hC) (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Y a))
    have := congrArg (UniversalEnvelopingAlgebra.lift ℂ π) hc
    rw [map_mul, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply, lift_casimir] at this
    exact this

open Langlands.Analysis.SkewFamilyGrowth in
/-- **Factorial growth of iterated Lie derivatives.** In an admissible `(𝔤, K)`-module with an
invariant inner product for which every `π(1 ⊗ X)`, `X ∈ 𝔤`, is skew-adjoint, there is a
constant `c` such that for every `v` there is `C` with
`‖π(1 ⊗ Y_{a₀}) ⋯ π(1 ⊗ Y_{a_{n-1}}) v‖ ≤ C cⁿ n!` for all words in the adapted basis `Y`. -/
theorem exists_word_bound (hGK : R.IsGKModule ρ π)
    (hadm : Langlands.Archimedean.IsAdmissibleGKModule ρ)
    (hskew : ∀ (X : R.lieAlgebra) (x y : E),
      ⟪π ((1 : ℂ) ⊗ₜ[ℝ] X) x, y⟫_ℂ = -⟪x, π ((1 : ℂ) ⊗ₜ[ℝ] X) y⟫_ℂ)
    (hY : IsAdapted Y s) :
    ∃ c : ℝ, ∀ v : E, ∃ C : ℝ, ∀ (n : ℕ) (a : Fin n → Fin N),
      ‖(List.ofFn fun i => π ((1 : ℂ) ⊗ₜ[ℝ] Y (a i))).prod v‖ ≤ C * c ^ n * n ! :=
  ⟨_, fun v => (hyp hGK hadm hskew hY).exists_bound v⟩

end InfinitesimalBound

end Langlands.RealReductive
