import Langlands.Representation.Unitary.DiscretePart
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Completion and restriction of spectral components -/

noncomputable section

open scoped ENNReal lp

set_option autoImplicit false

namespace Langlands.Analysis

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : J → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, CompleteSpace (E i)]

/-- An exact sum of squared norms on dense packet data gives an isometric
map into the Hilbert sum. Each bounded component action extends the
intertwining identity from the packet data. -/
theorem exists_equivariant_components_of_hasSum_norm
    (D : Submodule ℂ H) (hD : Dense (D : Set H)) (B : ∀ i, D →ₗ[ℂ] E i)
    (hGram : ∀ x : D, HasSum (fun i => ‖B i x‖ ^ 2) (‖(x : H)‖ ^ 2))
    {G : Type*} (R : G → H →L[ℂ] H) (U : ∀ i, G → E i →L[ℂ] E i)
    (hInv : ∀ g (x : D), R g x ∈ D)
    (hAct : ∀ i g (x : D), B i ⟨R g x, hInv g x⟩ = U i g (B i x)) :
    ∃ T : H →ₗᵢ[ℂ] lp E 2, (∀ (x : D) i, T x i = B i x) ∧
      ∀ i g x, T (R g x) i = U i g (T x i) := by
  have hTwo : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  have hmem (x : D) : Memℓp (fun i => B i x) 2 := by
    apply memℓp_gen
    simpa only [hTwo, Real.rpow_natCast] using (hGram x).summable
  let A : D →ₗ[ℂ] lp E 2 :=
    { toFun := fun x => ⟨fun i => B i x, hmem x⟩
      map_add' := fun x y => lp.ext (funext fun i => map_add (B i) x y)
      map_smul' := fun c x => lp.ext (funext fun i => map_smul (B i) c x) }
  have hN (x : D) : ‖A x‖ = ‖D.subtype x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (A x)
    have h' : ‖A x‖ ^ 2 = ∑' i, ‖B i x‖ ^ 2 := by
      change ‖A x‖ ^ 2 = ∑' i, ‖A x i‖ ^ 2
      simpa only [hTwo, Real.rpow_natCast] using h
    exact h'.trans (hGram x).tsum_eq
  have hd : DenseRange D.subtype := by simpa [DenseRange, Submodule.range_subtype] using hD
  let T := A.extendOfIsometry hd hN
  have hT (x : D) (i : J) : T x i = B i x := by
    change (A.extendOfIsometry hd hN (D.subtype x)) i = B i x
    rw [LinearMap.extendOfIsometry_eq]
    rfl
  refine ⟨T, hT, fun i g x => ?_⟩
  let Ti := (lp.evalCLM ℂ E 2 i).comp T.toContinuousLinearMap
  have he : Ti.comp (R g) = (U i g).comp Ti := by
    apply ContinuousLinearMap.ext
    have heq : (fun y : H => Ti (R g y)) = fun y : H => U i g (Ti y) := hd.equalizer
      (Ti.continuous.comp (R g).continuous) ((U i g).continuous.comp Ti.continuous) (by
        funext y
        change T (R g y) i = U i g (T y i)
        rw [hT ⟨R g y, hInv g y⟩ i, hT y i]
        exact hAct i g y)
    exact congrFun heq
  exact DFunLike.congr_fun he x

/-- If a continuous spectral component has invariant kernel on an
irreducible subrepresentation, nonvanishing anywhere on the subrepresentation
implies nonvanishing on every nonzero vector in it. -/
theorem map_ne_zero_of_isIrreducibleSubrepresentation
    {G W : Type*} [Monoid G] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (ρ : Representation ℂ G H) {P : Submodule ℂ H}
    (hP : IsIrreducibleSubrepresentation ρ P) (B : H →L[ℂ] W)
    (hInv : ∀ g x, x ∈ P → B x = 0 → B (ρ g x) = 0)
    (hB : ∃ y ∈ P, B y ≠ 0) {x : H} (hxP : x ∈ P) (hx : x ≠ 0) : B x ≠ 0 := by
  let N := P ⊓ LinearMap.ker B.toLinearMap
  have hClosed : IsClosed (N : Set H) :=
    hP.1.inter (isClosed_singleton.preimage B.continuous)
  have hStable (g : G) (z : H) (hz : z ∈ N) : ρ g z ∈ N :=
    ⟨hP.2.2.1 g z hz.1, hInv g z hz.1 hz.2⟩
  obtain hN | hN := hP.2.2.2 N inf_le_left hClosed hStable
  · intro hxB
    have hxN : x ∈ N := ⟨hxP, hxB⟩
    rw [hN, Submodule.mem_bot] at hxN
    exact hx hxN
  · obtain ⟨y, hyP, hy⟩ := hB
    have hyN : y ∈ N := by
      rw [hN]
      exact hyP
    exact (hy hyN.2).elim

omit [∀ i, CompleteSpace (E i)] in
/-- In an equivariant isometric decomposition, an irreducible
subrepresentation has a component that is nonzero on every nonzero
vector of that subrepresentation. -/
theorem exists_component_ne_zero_on_irreducible
    {G : Type*} [Monoid G] (ρ : Representation ℂ G H) {P : Submodule ℂ H}
    (hP : IsIrreducibleSubrepresentation ρ P) (T : H →ₗᵢ[ℂ] lp E 2)
    (U : ∀ i, G → E i →L[ℂ] E i) (hU : ∀ i g x, T (ρ g x) i = U i g (T x i)) :
    ∃ i, ∀ x ∈ P, x ≠ 0 → T x i ≠ 0 := by
  obtain ⟨y, hy, hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP.2.1
  have hTy : T y ≠ 0 := fun h => hy₀ (T.injective (h.trans (map_zero T).symm))
  obtain ⟨i, hi⟩ : ∃ i, T y i ≠ 0 := by
    by_contra! h
    exact hTy (lp.ext (funext h))
  let B := (lp.evalCLM ℂ E 2 i).comp T.toContinuousLinearMap
  refine ⟨i, fun x hx hx₀ => map_ne_zero_of_isIrreducibleSubrepresentation ρ hP B ?_
    ⟨y, hy, hi⟩ hx hx₀⟩
  intro g z _ hz
  change T (ρ g z) i = 0
  rw [hU, show T z i = 0 from hz, map_zero]

end Langlands.Analysis
