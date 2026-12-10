import Langlands.Representation.Archimedean.MinusWedgeCasimirAnnihilationStatement

/-!
# `Ω_𝔨 + Z` acts by zero on `Λ^q 𝔭⁻`

This file proves `MinusWedgeCasimirAnnihilationStatement`. The proof transports the symmetry and
the `𝔤`-invariance of the Casimir data through bilinear maps, derives
`Σᵢ [Y, pr₊(aᵢ)] ⊗ pr₋(bᵢ) = Σᵢ pr₀(aᵢ) ⊗ [pr₀(bᵢ), Y]` for `Y ∈ 𝔭⁻`, and deduces from it that
the diagonal terms of the action on `Λ^q 𝔭⁻` cancel against `Z` and that the cross terms are
symmetric tensors, killed by alternating maps. See `MinusWedgeCasimirAnnihilation.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uM uN uι

/-- The Lie bracket of `𝔤` as a bilinear map. -/
def lieBracketBilin (L : Type uL) [LieRing L] [LieAlgebra ℂ L] : L →ₗ[ℂ] L →ₗ[ℂ] L :=
  LinearMap.mk₂ ℂ (fun x y : L => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul

@[simp]
theorem lieBracketBilin_apply {L : Type uL} [LieRing L] [LieAlgebra ℂ L] (x y : L) :
    lieBracketBilin L x y = ⁅x, y⁆ :=
  rfl

/-- Transport of the symmetry of a tensor `Σᵢ aᵢ ⊗ bᵢ` through a bilinear map. -/
theorem sum_bilin_eq_of_tensor_symm {L : Type uL} [AddCommGroup L] [Module ℂ L]
    {ι : Type uι} [Fintype ι] {a b : ι → L}
    (hsym : ∑ i, a i ⊗ₜ[ℂ] b i = ∑ i, b i ⊗ₜ[ℂ] a i)
    {N : Type uN} [AddCommGroup N] [Module ℂ N] (γ : L →ₗ[ℂ] L →ₗ[ℂ] N) :
    ∑ i, γ (a i) (b i) = ∑ i, γ (b i) (a i) := by
  have h := congrArg (TensorProduct.lift γ) hsym
  simpa only [map_sum, TensorProduct.lift.tmul] using h

/-- Transport of the `𝔤`-invariance of a tensor `Σᵢ aᵢ ⊗ bᵢ` through a bilinear map. -/
theorem sum_bilin_lie_add_eq_zero {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
    {ι : Type uι} [Fintype ι] {a b : ι → L}
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0)
    {N : Type uN} [AddCommGroup N] [Module ℂ N] (γ : L →ₗ[ℂ] L →ₗ[ℂ] N) (x : L) :
    ∑ i, (γ ⁅x, a i⁆ (b i) + γ (a i) ⁅x, b i⁆) = 0 := by
  have h := congrArg (TensorProduct.lift γ) (hinv x)
  simpa only [map_sum, map_add, TensorProduct.lift.tmul, map_zero] using h

namespace HermitianGrading

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair K L} (G : HermitianGrading P)

/-! ### The projections on the three eigenspaces -/

theorem projZero_of_mem_kAlgebra {X : L} (hX : X ∈ P.kAlgebra) : G.projZero X = X := by
  rw [projZero_apply, (G.mem_kAlgebra_iff X).mp hX, lie_zero, sub_zero]

theorem projZero_of_mem_minus {Y : L} (hY : Y ∈ G.minus) : G.projZero Y = 0 := by
  rw [mem_minus_iff] at hY
  rw [projZero_apply, hY, lie_neg, hY, neg_neg, sub_self]

theorem projMinus_of_mem_minus {Y : L} (hY : Y ∈ G.minus) : G.projMinus Y = Y := by
  rw [mem_minus_iff] at hY
  rw [projMinus_apply, hY, lie_neg, hY, neg_neg, sub_neg_eq_add]
  module

theorem projMinus_of_mem_kAlgebra {X : L} (hX : X ∈ P.kAlgebra) : G.projMinus X = 0 := by
  rw [projMinus_apply, (G.mem_kAlgebra_iff X).mp hX, lie_zero, sub_zero, smul_zero]

theorem projPlus_add_projZero_add_projMinus (X : L) :
    G.projPlus X + G.projZero X + G.projMinus X = X := by
  rw [projPlus_apply, projZero_apply, projMinus_apply]
  module

/-- `[𝔭⁻, 𝔭⁺] ⊆ 𝔨`. -/
theorem lie_minus_plus_mem_kAlgebra {Y X : L} (hY : Y ∈ G.minus) (hX : X ∈ G.plus) :
    ⁅Y, X⁆ ∈ P.kAlgebra := by
  rw [← lie_skew]
  exact neg_mem (G.lie_plus_minus_mem_kAlgebra hX hY)

/-- `[𝔭⁻, 𝔨] ⊆ 𝔭⁻`. -/
theorem lie_minus_kAlgebra_mem_minus {Y X : L} (hY : Y ∈ G.minus) (hX : X ∈ P.kAlgebra) :
    ⁅Y, X⁆ ∈ G.minus := by
  rw [← lie_skew]
  exact G.minus.neg_mem (G.lie_mem_minus hX hY)

/-- For `Y ∈ 𝔭⁻`, `pr₀ [Y, X] = [Y, pr₊ X]`. -/
theorem projZero_lie_of_mem_minus {Y : L} (hY : Y ∈ G.minus) (X : L) :
    G.projZero ⁅Y, X⁆ = ⁅Y, G.projPlus X⁆ := by
  conv_lhs => rw [← G.projPlus_add_projZero_add_projMinus X]
  rw [lie_add, lie_add, map_add, map_add,
    G.projZero_of_mem_kAlgebra (G.lie_minus_plus_mem_kAlgebra hY (G.projPlus_mem_plus X)),
    G.projZero_of_mem_minus (G.lie_minus_kAlgebra_mem_minus hY (G.projZero_mem_kAlgebra X)),
    G.lie_minus_minus hY (G.projMinus_mem_minus X), map_zero, add_zero, add_zero]

/-- For `Y ∈ 𝔭⁻`, `pr₋ [Y, X] = [Y, pr₀ X]`. -/
theorem projMinus_lie_of_mem_minus {Y : L} (hY : Y ∈ G.minus) (X : L) :
    G.projMinus ⁅Y, X⁆ = ⁅Y, G.projZero X⁆ := by
  conv_lhs => rw [← G.projPlus_add_projZero_add_projMinus X]
  rw [lie_add, lie_add, map_add, map_add,
    G.projMinus_of_mem_kAlgebra (G.lie_minus_plus_mem_kAlgebra hY (G.projPlus_mem_plus X)),
    G.projMinus_of_mem_minus (G.lie_minus_kAlgebra_mem_minus hY (G.projZero_mem_kAlgebra X)),
    G.lie_minus_minus hY (G.projMinus_mem_minus X), map_zero, add_zero, zero_add]

/-- The projection `pr₋ : 𝔤 → 𝔭⁻`, with values in `𝔭⁻`. -/
def minusProj : L →ₗ[ℂ] G.minus :=
  LinearMap.codRestrict G.minus G.projMinus G.projMinus_mem_minus

variable {ι : Type uι} [Fintype ι]

omit [Fintype ι] in
@[simp]
theorem coe_kFamily (c : ι → L) (i : ι) : (G.kFamily c i : L) = G.projZero (c i) :=
  rfl

theorem coe_casimirBracket (a b : ι → L) :
    (G.casimirBracket a b : L) = ∑ i, ⁅G.projPlus (a i), G.projMinus (b i)⁆ :=
  rfl

omit [Fintype ι] in
theorem minusProj_lie_kFamily (c : ι → L) (i : ι) (Y : G.minus) :
    G.minusProj ⁅G.projZero (c i), (Y : L)⁆ = G.minusBracket (G.kFamily c i) Y :=
  Subtype.ext (G.projMinus_of_mem_minus (G.lie_mem_minus (G.projZero_mem_kAlgebra _) Y.2))

/-! ### Consequences of the invariance of the Casimir data -/

/-- For `Y ∈ 𝔭⁻`, `Σᵢ [Y, pr₊(aᵢ)] ⊗ pr₋(bᵢ) = Σᵢ pr₀(aᵢ) ⊗ [pr₀(bᵢ), Y]`, through any bilinear
map: the component of the invariance identity in `𝔨 ⊗ 𝔭⁻`. -/
theorem sum_bilin_lie_projPlus_eq {a b : ι → L}
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0)
    {N : Type uN} [AddCommGroup N] [Module ℂ N] (γ : L →ₗ[ℂ] L →ₗ[ℂ] N) {Y : L}
    (hY : Y ∈ G.minus) :
    ∑ i, γ ⁅Y, G.projPlus (a i)⁆ (G.projMinus (b i)) =
      ∑ i, γ (G.projZero (a i)) ⁅G.projZero (b i), Y⁆ := by
  have h := sum_bilin_lie_add_eq_zero hinv ((γ.comp G.projZero).compl₂ G.projMinus) Y
  simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, G.projZero_lie_of_mem_minus hY,
    G.projMinus_lie_of_mem_minus hY, Finset.sum_add_distrib] at h
  rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_neg, lie_skew]

/-- The diagonal part: `Σᵢ [pr₀(aᵢ), [pr₀(bᵢ), Y]] + [Z, Y] = 0` for `Y ∈ 𝔭⁻`. -/
theorem sum_lie_projZero_lie_add_casimirBracket {a b : ι → L}
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0) {Y : L}
    (hY : Y ∈ G.minus) :
    ∑ i, ⁅G.projZero (a i), ⁅G.projZero (b i), Y⁆⁆ + ⁅(G.casimirBracket a b : L), Y⁆ = 0 := by
  have h := G.sum_bilin_lie_projPlus_eq hinv (lieBracketBilin L) hY
  simp only [lieBracketBilin_apply] at h
  rw [← h, coe_casimirBracket]
  simp only [lie_lie, G.lie_minus_minus hY (G.projMinus_mem_minus _), lie_zero, sub_zero]
  rw [← lie_sum, ← lie_skew _ Y, add_neg_cancel]

omit [LieAlgebra ℂ L] in
/-- For `y, y' ∈ 𝔭⁻` (which commute), `[[y', X], y] = [[y, X], y']`. -/
theorem lie_lie_comm_of_lie_eq_zero {y y' : L} (h : ⁅y, y'⁆ = 0) (X : L) :
    ⁅⁅y', X⁆, y⁆ = ⁅⁅y, X⁆, y'⁆ := by
  rw [← lie_skew ⁅y', X⁆ y, ← lie_skew ⁅y, X⁆ y', leibniz_lie y y' X, h, zero_lie, zero_add]

/-! ### Alternating maps in two slots -/

section Slots

variable {M : Type uM} [AddCommGroup M] [Module ℂ M] {q : ℕ}
  (f : G.minus [⋀^Fin q]→ₗ[ℂ] M) (Y : Fin q → G.minus) {j l : Fin q} (hjl : j ≠ l)

/-- `(u, v) ↦ f(Y₁, …, pr₋ u, …, pr₋ v, …, Y_q)`, with `pr₋ u` in slot `j` and `pr₋ v` in slot
`l`, as a bilinear map on `𝔤`. -/
def slotPairForm : L →ₗ[ℂ] L →ₗ[ℂ] M :=
  LinearMap.mk₂ ℂ
    (fun u v => f (Function.update (Function.update Y j (G.minusProj u)) l (G.minusProj v)))
    (fun u u' v => by simp only [map_add, Function.update_comm hjl, f.map_update_add])
    (fun c u v => by simp only [map_smul, Function.update_comm hjl, f.map_update_smul])
    (fun u v v' => by simp only [map_add, f.map_update_add])
    (fun c u v => by simp only [map_smul, f.map_update_smul])

theorem slotPairForm_apply (u v : L) :
    G.slotPairForm f Y hjl u v =
      f (Function.update (Function.update Y j (G.minusProj u)) l (G.minusProj v)) :=
  rfl

theorem slotPairForm_self (w : L) : G.slotPairForm f Y hjl w w = 0 := by
  rw [slotPairForm_apply]
  exact f.map_eq_zero_of_eq _
    (by rw [Function.update_of_ne hjl, Function.update_self, Function.update_self]) hjl

theorem slotPairForm_antisymm (u v : L) :
    G.slotPairForm f Y hjl u v = -G.slotPairForm f Y hjl v u := by
  have h := G.slotPairForm_self f Y hjl (u + v)
  simp only [map_add, LinearMap.add_apply, G.slotPairForm_self f Y hjl, zero_add,
    add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

include hjl in
/-- The cross terms: for `j ≠ l`,
`Σᵢ f(…, [pr₀(bᵢ), Y_j], …, [pr₀(aᵢ), Y_l], …) = 0`. -/
theorem sum_cross_eq_zero {a b : ι → L}
    (hsym : ∑ i, a i ⊗ₜ[ℂ] b i = ∑ i, b i ⊗ₜ[ℂ] a i)
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0) :
    ∑ i, f (Function.update (Function.update Y j (G.minusBracket (G.kFamily b i) (Y j))) l
      (G.minusBracket (G.kFamily a i) (Y l))) = 0 := by
  obtain ⟨β, hβ⟩ : ∃ β, β = G.slotPairForm f Y hjl := ⟨_, rfl⟩
  obtain ⟨y, hyY⟩ : ∃ y : L, y = (Y j : L) := ⟨_, rfl⟩
  obtain ⟨y', hyY'⟩ : ∃ y' : L, y' = (Y l : L) := ⟨_, rfl⟩
  have hy : y ∈ G.minus := hyY ▸ (Y j).2
  have hy' : y' ∈ G.minus := hyY' ▸ (Y l).2
  have hterm : ∀ i, f (Function.update (Function.update Y j
      (G.minusBracket (G.kFamily b i) (Y j))) l (G.minusBracket (G.kFamily a i) (Y l))) =
      β ⁅G.projZero (b i), y⁆ ⁅G.projZero (a i), y'⁆ := by
    intro i
    rw [hβ, hyY, hyY', slotPairForm_apply, G.minusProj_lie_kFamily, G.minusProj_lie_kFamily]
  simp only [hterm]
  -- the symmetry of the Casimir data
  have h1 : ∑ i, β ⁅G.projZero (b i), y⁆ ⁅G.projZero (a i), y'⁆ =
      ∑ i, β ⁅G.projZero (a i), y⁆ ⁅G.projZero (b i), y'⁆ := by
    have := sum_bilin_eq_of_tensor_symm hsym
      ((β.compl₁₂ ((lieBracketBilin L).flip y ∘ₗ G.projZero)
        ((lieBracketBilin L).flip y' ∘ₗ G.projZero)).flip)
    simpa only [LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
      lieBracketBilin_apply] using this
  -- the invariance of the Casimir data
  have h2 : ∑ i, β ⁅G.projZero (a i), y⁆ ⁅G.projZero (b i), y'⁆ =
      ∑ i, β ⁅G.projZero (a i), y'⁆ ⁅G.projZero (b i), y⁆ := by
    have k1 := G.sum_bilin_lie_projPlus_eq hinv (β ∘ₗ (lieBracketBilin L).flip y) hy'
    have k2 := G.sum_bilin_lie_projPlus_eq hinv (β ∘ₗ (lieBracketBilin L).flip y') hy
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, lieBracketBilin_apply] at k1 k2
    rw [← k1, ← k2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_lie_comm_of_lie_eq_zero (G.lie_minus_minus hy hy')]
  -- the alternation of `f`
  have h3 : ∑ i, β ⁅G.projZero (a i), y'⁆ ⁅G.projZero (b i), y⁆ =
      -∑ i, β ⁅G.projZero (b i), y⁆ ⁅G.projZero (a i), y'⁆ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hβ]
    exact G.slotPairForm_antisymm f Y hjl _ _
  obtain ⟨T, hTdef⟩ : ∃ T, T = ∑ i, β ⁅G.projZero (b i), y⁆ ⁅G.projZero (a i), y'⁆ := ⟨_, rfl⟩
  rw [← hTdef] at h1 h3 ⊢
  have hT : T = -T := h1.trans (h2.trans h3)
  have h2T : (2 : ℂ) • T = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hT]
    exact neg_add_cancel T
  exact (smul_eq_zero.mp h2T).resolve_left two_ne_zero

end Slots

end HermitianGrading

open HermitianGrading in
/-- **`Ω_𝔨 + Z` acts by zero on `Λ^q 𝔭⁻`.** -/
theorem minusWedgeCasimirAnnihilation : MinusWedgeCasimirAnnihilationStatement := by
  intro K _ L _ _ P G ι _ a b hsym hinv M _ _ q f Y
  classical
  simp only [argumentDerivation_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  -- separate the terms in which both derivations act on the slot `j`
  have hsplit : ∀ i, (∑ l, f (Function.update
      (Function.update Y j (G.minusBracket (G.kFamily b i) (Y j))) l
      (G.minusBracket (G.kFamily a i)
        (Function.update Y j (G.minusBracket (G.kFamily b i) (Y j)) l)))) =
      f (Function.update Y j
        (G.minusBracket (G.kFamily a i) (G.minusBracket (G.kFamily b i) (Y j)))) +
      ∑ l ∈ Finset.univ.erase j, f (Function.update
        (Function.update Y j (G.minusBracket (G.kFamily b i) (Y j))) l
        (G.minusBracket (G.kFamily a i) (Y l))) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
      Function.update_idem]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  simp only [hsplit, Finset.sum_add_distrib]
  -- the diagonal terms cancel against `Z`
  have hdiag : ∑ i, f (Function.update Y j
        (G.minusBracket (G.kFamily a i) (G.minusBracket (G.kFamily b i) (Y j)))) +
      f (Function.update Y j (G.minusBracket (G.casimirBracket a b) (Y j))) = 0 := by
    have hlin : ∀ v : G.minus,
        f (Function.update Y j v) = f.toMultilinearMap.toLinearMap Y j v := fun v => rfl
    have e : ∑ i, G.minusBracket (G.kFamily a i) (G.minusBracket (G.kFamily b i) (Y j)) +
        G.minusBracket (G.casimirBracket a b) (Y j) = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_sum, coe_minusBracket_apply, coe_kFamily,
        Submodule.coe_zero]
      exact G.sum_lie_projZero_lie_add_casimirBracket hinv (Y j).2
    simp only [hlin]
    rw [← map_sum, ← map_add, e, map_zero]
  rw [add_right_comm, hdiag, zero_add, Finset.sum_comm]
  exact Finset.sum_eq_zero fun l hl =>
    G.sum_cross_eq_zero f Y (Finset.ne_of_mem_erase hl).symm hsym hinv

end Langlands.Archimedean
