import Langlands.Representation.Archimedean.GLPRVTensor
import Langlands.Representation.Archimedean.GLTensorPRVStatement

/-!
# Proof of the PRV component for `𝔤𝔩_n(ℂ)`

This file proves `PRVComponentStatement`: for representations `σ₁`, `σ₂` of `𝔤𝔩_n(ℂ)` on
finite-dimensional spaces with highest weight vectors of weights `μ₁`, `μ₂`, the tensor product
contains a highest weight vector of weight `ν`, the dominant rearrangement of `μ₁ + w₀μ₂`.

The proof is carried out for lowest weight vectors, after twisting by the involution
`θ(X)_{ij} = X_{n-1-i, n-1-j}`, which exchanges highest weight vectors of weight `μ` with lowest
weight vectors of weight `μ ∘ rev`. Put `ξ₁ = μ₁ ∘ rev`, `ξ₂ = μ₂ ∘ rev` and `ζ = ν ∘ rev`.
1. `w₁` is a lowest weight vector of weight `ξ₁` for `σ₁ ∘ θ`, which gives an injective module map
   `Q(ξ₁) → W₁` (`quotLift_injective`). The twisted highest weight vector `w₂` gives a lowest
   weight vector `b` of weight `ξ₂` for `σ₂` (`exists_highest_of_lowest`), hence an injective
   module map `Q(ξ₂) → W₂`.
2. In `C = Q(ζ)` the weight `ξ₁ + ξ₂ ∘ rev`, a permutation of `ζ`, carries a vector `c ≠ 0`, and
   the norm bound gives `E_{i,i+1}^{k_i+1} c = 0` for the gaps `k` of `ξ₁`
   (`IsLowestCyclic.pow_smul_eq_zero_of_normSq`).
3. The presentation of `Q(ξ₁)` over `U(𝔫⁺)` gives `L : Q(ξ₁) → C` commuting with `𝔫⁺` with
   `L(qgen) = c` (`exists_upEquivariant`); in the twisted module `Hom(Q(ξ₁), C)^θ` it is a lowest
   weight vector of weight `ξ₂` (`IsLowestCyclic.homθ_isWt`), which gives a module map
   `Φ : Q(ξ₂) → Hom(Q(ξ₁), C)^θ` with `Φ(qgen) = L`.
4. `Ψ(x ⊗ y) = Φ(y)(x)` is a nonzero module map `Q(ξ₁) ⊗ Q(ξ₂)^θ → C`, so the source contains a
   nonzero lowest weight vector of weight `ζ` (`exists_lowest_tensorθ`).
5. Its image in `W₁ ⊗ W₂` is nonzero, and untwisting gives the highest weight vector of weight
   `ν`.
-/

noncomputable section

namespace Langlands.Archimedean.GLPRV

open Langlands.Archimedean.VermaPBW Langlands.Algebra.UniversalEnveloping Kostant
open Langlands.Archimedean.BGChase (homLie tensorLie homLie_apply tensorLie_tmul)
open scoped TensorProduct

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {n : ℕ}

/-! ## Twisting by `θ` -/

section Twist

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (σ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)

theorem twist_eU_smul_of (p q : Fin n) (w : W) :
    eU p q • RepMod.of (σ.comp thetaLie) w =
      RepMod.of (σ.comp thetaLie) (σ (Matrix.single (Fin.rev p) (Fin.rev q) 1) w) := by
  rw [RepMod.eU_smul_of, LieHom.comp_apply, thetaLie_single]

theorem lowest_of_highest {μ : Fin n → ℂ} {w : W} (hw : IsHighestWeightVector σ μ w) :
    RepMod.of (σ.comp thetaLie) w ≠ 0 ∧
      (∀ p q : Fin n, q < p → eU p q • RepMod.of (σ.comp thetaLie) w = 0) ∧
      IsWt (μ ∘ Fin.revPerm) (RepMod.of (σ.comp thetaLie) w) := by
  refine ⟨fun h => hw.1 ((RepMod.of _).injective (h.trans (map_zero _).symm)),
    fun p q hqp => ?_, fun p => ?_⟩
  · rw [twist_eU_smul_of, hw.2.1 _ _ (Fin.rev_lt_rev.mpr hqp), map_zero]
  · rw [twist_eU_smul_of, hw.2.2, LinearEquiv.map_smul]
    rfl

theorem lowest_of_twisted_highest {μ : Fin n → ℂ} {b : W}
    (hup : ∀ p q : Fin n, p < q → eU p q • RepMod.of (σ.comp thetaLie) b = 0)
    (hwt : IsWt (μ ∘ Fin.revPerm) (RepMod.of (σ.comp thetaLie) b)) :
    (∀ p q : Fin n, q < p → eU p q • RepMod.of σ b = 0) ∧ IsWt μ (RepMod.of σ b) := by
  refine ⟨fun p q hqp => ?_, fun p => ?_⟩
  · have h := hup (Fin.rev p) (Fin.rev q) (Fin.rev_lt_rev.mpr hqp)
    rw [twist_eU_smul_of, Fin.rev_rev, Fin.rev_rev] at h
    have h0 : σ (Matrix.single p q 1) b = 0 :=
      (RepMod.of (σ.comp thetaLie)).injective (h.trans (map_zero _).symm)
    rw [RepMod.eU_smul_of, h0, map_zero]
  · have h := hwt (Fin.rev p)
    rw [twist_eU_smul_of, Fin.rev_rev] at h
    have h0 : σ (Matrix.single p p 1) b = μ p • b := by
      apply (RepMod.of (σ.comp thetaLie)).injective
      rw [h, LinearEquiv.map_smul]
      simp [Fin.revPerm_apply]
    rw [RepMod.eU_smul_of, h0, LinearEquiv.map_smul]

end Twist

/-- A weight with integral differences whose real part increases has natural adjacent gaps. -/
theorem exists_gap_of_intDiff {ζ : Fin n → ℂ} (hint : IntDiff ζ)
    (hmono : Monotone fun p => (ζ p).re) :
    ∃ k : Fin n → ℕ, ∀ i j : Fin n, (j : ℕ) = i + 1 → ζ j = ζ i + k i := by
  classical
  have h : ∀ i : Fin n, ∃ m : ℕ, ∀ j : Fin n, (j : ℕ) = i + 1 → ζ j = ζ i + m := by
    intro i
    by_cases hi : (i : ℕ) + 1 < n
    · obtain ⟨z, hz⟩ := hint ⟨i + 1, hi⟩ i
      have hle : i ≤ ⟨i + 1, hi⟩ := by rw [Fin.le_def]; simp
      have hre := hmono hle
      have hzre : (z : ℝ) = (ζ ⟨i + 1, hi⟩).re - (ζ i).re := by
        have := congrArg Complex.re hz
        simp only [Complex.sub_re, Complex.intCast_re] at this
        linarith
      have hz0 : 0 ≤ z := by
        have : (0 : ℝ) ≤ z := by
          rw [hzre]
          simp only at hre
          linarith
        exact_mod_cast this
      refine ⟨z.toNat, fun j hj => ?_⟩
      have : j = ⟨i + 1, hi⟩ := Fin.ext hj
      subst this
      have hc : ((z.toNat : ℕ) : ℂ) = (z : ℂ) := by
        rw [show ((z.toNat : ℕ) : ℂ) = ((z.toNat : ℤ) : ℂ) by norm_cast, Int.toNat_of_nonneg hz0]
      rw [hc]
      linear_combination hz
    · exact ⟨0, fun j hj => by have := j.isLt; omega⟩
  choose k hk using h
  exact ⟨k, fun i j hij => hk i j hij⟩

/-- **Transfer to `W₁ ⊗ W₂`.** A nonzero lowest weight vector of weight `ζ` in `Q₁ ⊗ Q₂^θ`
maps, under injective module maps `Q₁ → W₁^θ` and `Q₂ → W₂`, to a highest weight vector of
weight `ζ ∘ rev` for `σ₁ ⊗ 1 + 1 ⊗ σ₂`. -/
theorem highest_of_lowest_tensor {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂]
    (σ₁ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W₁)
    (σ₂ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W₂)
    {Q₁ : Type*} [AddCommGroup Q₁] [Module (VermaGL.glU n) Q₁] [Module ℂ Q₁]
    [IsScalarTower ℂ (VermaGL.glU n) Q₁]
    {Q₂ : Type*} [AddCommGroup Q₂] [Module (VermaGL.glU n) Q₂] [Module ℂ Q₂]
    [IsScalarTower ℂ (VermaGL.glU n) Q₂]
    (j₁ : Q₁ →ₗ[VermaGL.glU n] RepMod (σ₁.comp thetaLie)) (j₂ : Q₂ →ₗ[VermaGL.glU n] RepMod σ₂)
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    {ζ : Fin n → ℂ} {v : RepMod (tensorRepθ (n := n) Q₁ Q₂)} (hv0 : v ≠ 0)
    (hvlow : ∀ p q : Fin n, q < p → eU p q • v = 0) (hvwt : IsWt ζ v) :
    IsHighestWeightVector (tensorAction σ₁ σ₂) (ζ ∘ Fin.revPerm)
      (TensorProduct.map ((RepMod.of (σ₁.comp thetaLie)).symm.toLinearMap ∘ₗ
          j₁.restrictScalars ℂ) ((RepMod.of σ₂).symm.toLinearMap ∘ₗ j₂.restrictScalars ℂ)
        ((RepMod.of (tensorRepθ (n := n) Q₁ Q₂)).symm v)) := by
  obtain ⟨J₁, hJ₁⟩ : ∃ J : Q₁ →ₗ[ℂ] W₁,
      J = (RepMod.of (σ₁.comp thetaLie)).symm.toLinearMap ∘ₗ j₁.restrictScalars ℂ := ⟨_, rfl⟩
  obtain ⟨J₂, hJ₂⟩ : ∃ J : Q₂ →ₗ[ℂ] W₂,
      J = (RepMod.of σ₂).symm.toLinearMap ∘ₗ j₂.restrictScalars ℂ := ⟨_, rfl⟩
  rw [← hJ₁, ← hJ₂]
  have hJ₁inj : Function.Injective J₁ := by
    rw [hJ₁]; exact (RepMod.of _).symm.injective.comp hj₁
  have hJ₂inj : Function.Injective J₂ := by
    rw [hJ₂]; exact (RepMod.of _).symm.injective.comp hj₂
  have hJ₁ι : ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (a : Q₁),
      J₁ (UniversalEnvelopingAlgebra.ι ℂ Y • a) = σ₁ (thetaLie Y) (J₁ a) := by
    intro Y a
    have e : j₁ a = RepMod.of (σ₁.comp thetaLie) (J₁ a) := by simp [hJ₁]
    rw [hJ₁]
    show (RepMod.of (σ₁.comp thetaLie)).symm (j₁ (UniversalEnvelopingAlgebra.ι ℂ Y • a)) = _
    rw [j₁.map_smul, e, RepMod.ι_smul_of, LinearEquiv.symm_apply_apply, ← hJ₁]
    rfl
  have hJ₂ι : ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (a : Q₂),
      J₂ (UniversalEnvelopingAlgebra.ι ℂ Y • a) = σ₂ Y (J₂ a) := by
    intro Y a
    have e : j₂ a = RepMod.of σ₂ (J₂ a) := by simp [hJ₂]
    rw [hJ₂]
    show (RepMod.of σ₂).symm (j₂ (UniversalEnvelopingAlgebra.ι ℂ Y • a)) = _
    rw [j₂.map_smul, e, RepMod.ι_smul_of, LinearEquiv.symm_apply_apply, ← hJ₂]
  have hint : ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (t : RepMod (tensorRepθ (n := n) Q₁ Q₂)),
      tensorAction σ₁ σ₂ (thetaLie Y) (TensorProduct.map J₁ J₂ ((RepMod.of _).symm t)) =
        TensorProduct.map J₁ J₂
          ((RepMod.of _).symm (UniversalEnvelopingAlgebra.ι ℂ Y • t)) := by
    intro Y t
    obtain ⟨t, rfl⟩ := (RepMod.of _).surjective t
    rw [RepMod.ι_smul_of, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    induction t using TensorProduct.inductionOn with
    | tmul a a' =>
      simp only [tensorAction, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        tensorRepθ, tensorLie_tmul, actLie_apply, LieHom.coe_comp, Function.comp_apply, map_add,
        hJ₁ι, hJ₂ι]
    | add a a' ha ha' => simp only [map_add, ha, ha']
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    apply hv0
    have h1 : (RepMod.of (tensorRepθ (n := n) Q₁ Q₂)).symm v = 0 :=
      TensorProduct.map_injective_of_flat_flat J₁ J₂ hJ₁inj hJ₂inj (hx.trans (map_zero _).symm)
    rw [← LinearEquiv.apply_symm_apply (RepMod.of (tensorRepθ (n := n) Q₁ Q₂)) v, h1, map_zero]
  · intro p q hpq
    have hY : Matrix.single p q (1 : ℂ) = thetaLie (Matrix.single (Fin.rev p) (Fin.rev q) 1) := by
      rw [thetaLie_single, Fin.rev_rev, Fin.rev_rev]
    rw [hY, hint, show UniversalEnvelopingAlgebra.ι ℂ (Matrix.single (Fin.rev p) (Fin.rev q) 1) =
      eU (Fin.rev p) (Fin.rev q) from rfl, hvlow _ _ (Fin.rev_lt_rev.mpr hpq), map_zero, map_zero]
  · intro p
    have hY : Matrix.single p p (1 : ℂ) = thetaLie (Matrix.single (Fin.rev p) (Fin.rev p) 1) := by
      rw [thetaLie_single, Fin.rev_rev]
    rw [hY, hint, show UniversalEnvelopingAlgebra.ι ℂ (Matrix.single (Fin.rev p) (Fin.rev p) 1) =
      eU (Fin.rev p) (Fin.rev p) from rfl, hvwt (Fin.rev p), LinearEquiv.map_smul, map_smul]
    rfl

/-- **The PRV component for `𝔤𝔩_n(ℂ)`.** -/
theorem prvComponent : PRVComponentStatement.{u, v} := by
  intro n W₁ W₂ _ _ _ _ _ _ σ₁ σ₂ μ₁ μ₂ w₁ w₂ hw₁ hw₂ τ hanti
  classical
  obtain ⟨hm₁0, hm₁low, hm₁wt⟩ := lowest_of_highest σ₁ hw₁
  obtain ⟨hm₂0, hm₂low, hm₂wt⟩ := lowest_of_highest σ₂ hw₂
  set ξ₁ : Fin n → ℂ := μ₁ ∘ Fin.revPerm with hξ₁
  set ξ₂ : Fin n → ℂ := μ₂ ∘ Fin.revPerm with hξ₂
  -- `Q(ξ₁) ↪ W₁`
  obtain ⟨k₁, hgap₁, hrel₁⟩ := exists_lowest_data hm₁0 hm₁low hm₁wt
  have hg₁ := isLowestCyclic_qgen ξ₁ k₁ hgap₁
  have hq₁ := qgen_ne_zero ξ₁ k₁ hgap₁
  have hj₁inj := quotLift_injective hm₁low hm₁wt hrel₁ hgap₁ hm₁0
  -- the lowest weight vector `b` of `σ₂` and `Q(ξ₂) ↪ W₂`
  obtain ⟨b, hb0, hbwt, hbup⟩ := exists_highest_of_lowest hm₂0 hm₂low hm₂wt
  obtain ⟨b₀, rfl⟩ := (RepMod.of (σ₂.comp thetaLie)).surjective b
  obtain ⟨hb'low, hb'wt⟩ := lowest_of_twisted_highest σ₂ hbup hbwt
  have hb'0 : RepMod.of σ₂ b₀ ≠ 0 := by
    intro h
    apply hb0
    rw [show b₀ = 0 from (RepMod.of σ₂).injective (h.trans (map_zero _).symm), map_zero]
  obtain ⟨k₂, hgap₂, hrel₂⟩ := exists_lowest_data hb'0 hb'low hb'wt
  have hg₂ := isLowestCyclic_qgen ξ₂ k₂ hgap₂
  have hj₂inj := quotLift_injective hb'low hb'wt hrel₂ hgap₂ hb'0
  -- the module `C = Q(ζ)`
  set ν : Fin n → ℂ := fun p => μ₁ (τ p) + μ₂ (Fin.rev (τ p)) with hν
  set ζ : Fin n → ℂ := ν ∘ Fin.revPerm with hζ
  have hint₁ : IntDiff μ₁ := fun p q => by
    simpa [hξ₁, Fin.revPerm_apply] using hg₁.intDiff (Fin.rev p) (Fin.rev q)
  have hint₂ : IntDiff μ₂ := fun p q => by
    simpa [hξ₂, Fin.revPerm_apply] using hg₂.intDiff (Fin.rev p) (Fin.rev q)
  have hintζ : IntDiff ζ := fun p q => by
    obtain ⟨z1, h1⟩ := hint₁ (τ (Fin.rev p)) (τ (Fin.rev q))
    obtain ⟨z2, h2⟩ := hint₂ (Fin.rev (τ (Fin.rev p))) (Fin.rev (τ (Fin.rev q)))
    refine ⟨z1 + z2, ?_⟩
    simp only [hζ, hν, Function.comp_apply, Fin.revPerm_apply]
    push_cast
    linear_combination h1 + h2
  have hmonoζ : Monotone fun p => (ζ p).re := fun a b hab => hanti (Fin.rev_le_rev.mpr hab)
  obtain ⟨kζ, hgapζ⟩ := exists_gap_of_intDiff hintζ hmonoζ
  have hgC := isLowestCyclic_qgen ζ kζ hgapζ
  have hqC := qgen_ne_zero ζ kζ hgapζ
  -- the extremal vector `c ∈ C` of weight `ξ₁ + ξ₂ ∘ rev`
  set π : Equiv.Perm (Fin n) := (Fin.revPerm.trans τ).trans Fin.revPerm with hπ
  set ν' : Fin n → ℂ := ξ₁ + ξ₂ ∘ Fin.revPerm with hν'
  have hζν' : ζ ∘ π.symm = ν' := by
    funext j
    obtain ⟨i, rfl⟩ := π.surjective j
    simp [hζ, hν, hν', hπ, hξ₁, hξ₂, Fin.revPerm_apply]
  obtain ⟨c, hc0, hcwt⟩ := exists_isWt_perm
    (fun i j hij => ⟨hgC.raise_nil hij, hgC.lower_nil hij⟩) π.symm ζ _ hqC hgC.isWt hgC.intDiff
  rw [hζν'] at hcwt
  have hnormν' : normSq ν' = normSq ζ := by rw [← hζν', normSq_comp_perm]
  have hmono₂ := monotone_re_of_gap hgap₂
  have hcrel : ∀ i j : Fin n, (j : ℕ) = i + 1 → eU i j ^ (k₁ i + 1) • c = 0 := by
    intro i j hij
    have hne : i ≠ j := fun h => by rw [h] at hij; omega
    refine hgC.pow_smul_eq_zero_of_normSq hcwt hnormν' hne (k₁ i + 1) (Nat.succ_pos _) ?_
    have h1 : ξ₁ j = ξ₁ i + k₁ i := hgap₁ i j hij
    have hlt : Fin.rev j ≤ Fin.rev i := Fin.rev_le_rev.mpr (by rw [Fin.le_def]; omega)
    have h2 := hmono₂ hlt
    simp only [hν', Pi.add_apply, Function.comp_apply, Fin.revPerm_apply, h1, Complex.add_re,
      Complex.natCast_re] at h2 ⊢
    push_cast
    linarith
  -- the map `L` and the module map `Φ`
  obtain ⟨L, hLq, hLup⟩ := exists_upEquivariant c hg₁ hq₁ hcrel
  have hLwt : IsWt ν' (L (qgen ξ₁ k₁)) := hLq ▸ hcwt
  have hHlow := homθ_lower (C := VermaQuot ζ kζ) L hLup
  have hHwt := hg₁.homθ_isWt L hLup hLwt
  have hξ₂eq : (ν' - ξ₁) ∘ Fin.revPerm = ξ₂ := by
    funext r
    simp [hν', hξ₂, Fin.revPerm_apply]
  rw [hξ₂eq] at hHwt
  have hL0 : RepMod.of (homRepθ (n := n) (VermaQuot ξ₁ k₁) (VermaQuot ζ kζ)) L ≠ 0 := by
    intro h
    have hL : L = 0 := (RepMod.of _).injective (h.trans (map_zero _).symm)
    apply hc0
    rw [← hLq, hL, LinearMap.zero_apply]
  have := hg₁.finite
  have := hgC.finite
  have hHrel := rel_of_gap hL0 hHlow hHwt hgap₂
  have hΦ : (RepMod.of (homRepθ (n := n) (VermaQuot ξ₁ k₁) (VermaQuot ζ kζ))).symm
      (quotLift _ hHlow hHwt hHrel (qgen ξ₂ k₂)) (qgen ξ₁ k₁) ≠ 0 := by
    rw [quotLift_qgen, LinearEquiv.symm_apply_apply, hLq]
    exact hc0
  obtain ⟨v, hv0, hvlow, hvwt⟩ := exists_lowest_tensorθ _ hg₁ hg₂ hgC hΦ
  -- the image in `W₁ ⊗ W₂`
  have hνζ : ζ ∘ Fin.revPerm = ν := by
    funext p
    simp [hζ, Fin.revPerm_apply]
  rw [← hνζ]
  exact ⟨_, highest_of_lowest_tensor σ₁ σ₂ _ _ hj₁inj hj₂inj hv0 hvlow hvwt⟩

end Langlands.Archimedean.GLPRV
