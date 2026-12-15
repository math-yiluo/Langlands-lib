import Langlands.Representation.RealReductive.IndexTwoExtensionStatement
import Langlands.Representation.Archimedean.UnitaryCommutant
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Extending a stable unitary representation across an involution -/

noncomputable section

open scoped SemidirectProduct InnerProductSpace
open SemidirectProduct

namespace Langlands.RealReductive

universe u v w s

namespace IndexTwo

variable {G : Type u} [Group G]
  {A : Type v} [Group A]
  {a : A} {φ : A →* MulAut G}

private theorem twice (φ : A →* MulAut G) (haa : a * a = 1) (g : G) :
    φ a (φ a g) = g := by
  change (φ a * φ a) g = g
  rw [← map_mul, haa, map_one, MulAut.one_apply]

variable [TopologicalSpace G] {π : HilbertRepresentation.{u,w} G}

private theorem normalize (haa : a * a = 1) (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (U : π.Space ≃ₗᵢ[ℂ] π.Space) (hU : ∀ g x, U (π.action g x) = π.action (φ a g) (U x)) :
    ∃ T : π.Space →L[ℂ] π.Space, (∀ x, T (T x) = x) ∧
      (∀ g x, T (π.action g x) = π.action (φ a g) (T x)) ∧
      ∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let : Nontrivial π.Space := hi.1
  let V := U.toLinearIsometry.toContinuousLinearMap
  obtain ⟨c, hc⟩ := Archimedean.exists_eq_scalar_of_unitary_commute π.action hu hi (V * V)
    (by
      intro g
      apply ContinuousLinearMap.ext
      intro x
      change U (U (π.action g x)) = π.action g (U (U x))
      rw [hU, hU, twice φ haa])
  have hsq (x : π.Space) : U (U x) = c • x := DFunLike.congr_fun hc x
  obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
  have hn : ‖c‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hx)
    rw [← norm_smul, ← hsq, U.norm_map, U.norm_map, one_mul]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ zero_lt_two
  have hnz : ‖z‖ = 1 := by
    have h : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hz, norm_inv, hn, inv_one]
    nlinarith [norm_nonneg z]
  refine ⟨z • V, ?_, ?_, (LinearMap.norm_map_iff_inner_map_map _).mp ?_⟩
  · intro y
    change z • U (z • U y) = y
    have hcn : c ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
    rw [map_smul, hsq, smul_smul, ← sq, hz, inv_smul_smul₀ hcn]
  · intro g y
    change z • U (π.action g y) = π.action (φ a g) (z • U y)
    rw [hU, map_smul]
  · intro y
    change ‖z • U y‖ = ‖y‖
    rw [norm_smul, hnz, one_mul, U.norm_map]

variable [TopologicalSpace A]

private theorem extend [DiscreteTopology A] (ha : a ≠ 1) (hA : ∀ b : A, b = 1 ∨ b = a) (haa : a * a = 1)
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (T : π.Space →L[ℂ] π.Space) (ht : ∀ x, T (T x) = x)
    (htw : ∀ g x, T (π.action g x) = π.action (φ a g) (T x))
    (htu : ∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) :
    ∃ ρ : HilbertRepresentation.{max u v, w} (G ⋊[φ] A),
      ρ.IsIrreducible ∧ ρ.IsUnitary ∧ ∃ e : π.Space ≃ₗᵢ[ℂ] ρ.Space,
        ∀ g x, e (π.action g x) = ρ.action (inl g) (e x) := by
  classical
  let S : A → (π.Space →L[ℂ] π.Space) := fun b => if b = 1 then 1 else T
  have s1 : S 1 = 1 := by simp [S]
  have sa : S a = T := by simp [S, ha]
  have sm (b c : A) : S (b * c) = S b * S c := by
    rcases hA b with rfl | rfl
    · rw [one_mul, s1, one_mul]
    rcases hA c with rfl | rfl
    · rw [mul_one, s1, mul_one]
    rw [haa, s1, sa]
    exact ContinuousLinearMap.ext fun x => (ht x).symm
  have sw (b : A) (g : G) : S b * π.action g = π.action (φ b g) * S b := by
    rcases hA b with rfl | rfl
    · rw [s1, map_one, MulAut.one_apply, one_mul, mul_one]
    rw [sa]
    exact ContinuousLinearMap.ext (htw g)
  let σ : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space) :=
    { toFun := fun p => π.action p.left * S p.right
      map_one' := by simp [s1]
      map_mul' := by
        intro p q
        simp only [mul_left, mul_right, map_mul, sm, mul_assoc]
        rw [← mul_assoc (S p.right), sw, mul_assoc] }
  have res (g : G) : σ (inl g) = π.action g := by
    change π.action g * S 1 = _
    rw [s1, mul_one]
  have cont : Archimedean.IsContinuousRepresentation σ := by
    have hS : Continuous (fun p : A × π.Space => S p.1 p.2) :=
      continuous_prod_of_discrete_left.mpr fun b => (S b).continuous
    have hp : Continuous (fun p : G × π.Space => π.action p.1 p.2) := π.continuous_action
    exact hp.comp (((continuous_left φ).comp continuous_fst).prodMk
      (hS.comp (((continuous_right φ).comp continuous_fst).prodMk continuous_snd)))
  let ρ : HilbertRepresentation (G ⋊[φ] A) :=
    { Space := π.Space, action := σ, continuous_action := cont }
  refine ⟨ρ, ⟨hi.1, ?_⟩, ?_, LinearIsometryEquiv.refl ℂ π.Space, ?_⟩
  · intro W hc hw
    apply hi.2 W hc
    intro g x hx
    rw [← res]
    exact hw (inl g) x hx
  · intro p x y
    change ⟪π.action p.left (S p.right x), π.action p.left (S p.right y)⟫_ℂ = ⟪x, y⟫_ℂ
    rw [hu]
    rcases hA p.right with h | h
    · rw [h, s1]; rfl
    · rw [h, sa, htu]
  · intro g x
    exact (DFunLike.congr_fun (res g) x).symm

variable {ρ : HilbertRepresentation.{max u v,s} (G ⋊[φ] A)}

/-- A map back to the small space with invariant kernel detects surjectivity of the inclusion. -/
private theorem surjective_of_kernel (hA : ∀ b : A, b = 1 ∨ b = a)
    (hi : π.IsIrreducible) (hu : π.IsUnitary) (hρ : ρ.IsIrreducible)
    (j : π.Space →ₗᵢ[ℂ] ρ.Space) (hj : ∀ g x, j (π.action g x) = ρ.action (inl g) (j x))
    (C : ρ.Space →L[ℂ] π.Space) (hne : C ≠ 0)
    (hg : ∀ g y, C (ρ.action (inl g) y) = π.action g (C y))
    (hr : ∀ y, C y = 0 → C (ρ.action (inr a) y) = 0) : Function.Surjective j := by
  have hinv : ∀ p, ∀ y ∈ C.ker, ρ.action p y ∈ C.ker := by
    intro p y hy
    change C y = 0 at hy
    change C (ρ.action p y) = 0
    rw [← inl_left_mul_inr_right p, map_mul, mul_apply_eq_comp, hg]
    rcases hA p.right with h | h
    · rw [h, map_one, map_one, one_apply_eq_self, hy, map_zero]
    · rw [h, hr y hy, map_zero]
  have hinj : Function.Injective C := by
    rcases hρ.2 _ C.isClosed_ker hinv with hb | ht
    · exact LinearMap.ker_eq_bot.mp hb
    · exact False.elim (hne (ContinuousLinearMap.ext fun y =>
        show y ∈ C.ker from ht.symm ▸ Submodule.mem_top))
  obtain ⟨c, hc⟩ := Archimedean.exists_eq_scalar_of_unitary_commute π.action hu hi
    (C.comp j.toContinuousLinearMap) (by
      intro g
      apply ContinuousLinearMap.ext
      intro x
      change C (j (π.action g x)) = π.action g (C (j x))
      rw [hj, hg])
  have he (x : π.Space) : C (j x) = c • x := DFunLike.congr_fun hc x
  have hcn : c ≠ 0 := by
    let : Nontrivial π.Space := hi.1
    obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
    intro h
    apply hx
    apply j.injective
    apply hinj
    rw [he, h, zero_smul, map_zero, map_zero]
  intro y
  exact ⟨c⁻¹ • C y, hinj (by rw [he, smul_inv_smul₀ hcn])⟩

private theorem surjective (hA : ∀ b : A, b = 1 ∨ b = a) (haa : a * a = 1)
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (T : π.Space →L[ℂ] π.Space) (ht : ∀ x, T (T x) = x)
    (htw : ∀ g x, T (π.action g x) = π.action (φ a g) (T x))
    (hρ : ρ.IsIrreducible) (huρ : ρ.IsUnitary)
    (j : π.Space →ₗᵢ[ℂ] ρ.Space) (hj : ∀ g x, j (π.action g x) = ρ.action (inl g) (j x)) :
    Function.Surjective j := by
  let J := ContinuousLinearMap.adjoint j.toContinuousLinearMap
  have pair (x : π.Space) (y : ρ.Space) : ⟪x, J y⟫_ℂ = ⟪j x, y⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right j.toContinuousLinearMap x y
  have hJ : J ≠ 0 := by
    let : Nontrivial π.Space := hi.1
    obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
    intro h
    have he := pair x (j x)
    rw [h, zero_apply, inner_zero_right, j.inner_map_map] at he
    exact hx (inner_self_eq_zero.mp he.symm)
  have hJg (g : G) (y : ρ.Space) : J (ρ.action (inl g) y) = π.action g (J y) := by
    apply ext_inner_left ℂ
    intro x
    obtain ⟨z, rfl⟩ : ∃ z, π.action g z = x := by
      refine ⟨π.action g⁻¹ x, ?_⟩
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
        one_apply_eq_self]
    rw [pair, hj, huρ, hu, pair]
  let R := ρ.action (inr a)
  have hR (y : ρ.Space) : R (R y) = y := by
    change (ρ.action (inr a) * ρ.action (inr a)) y = y
    rw [← map_mul, ← map_mul, haa, map_one, map_one, one_apply_eq_self]
  have hRg (g : G) (y : ρ.Space) : R (ρ.action (inl g) y) = ρ.action (inl (φ a g)) (R y) := by
    have e : (inr a * inl g : G ⋊[φ] A) = inl (φ a g) * inr a := by ext <;> simp
    change (ρ.action (inr a) * ρ.action (inl g)) y = (ρ.action (inl (φ a g)) * ρ.action (inr a)) y
    rw [← map_mul, ← map_mul, e]
  let C := J + T.comp (J.comp R)
  have hC (y : ρ.Space) : C y = J y + T (J (R y)) := rfl
  by_cases hz : C = 0
  · apply surjective_of_kernel hA hi hu hρ j hj J hJ hJg
    intro y hy
    have he := hC (R y)
    rw [hz, zero_apply, hR, hy, map_zero, add_zero] at he
    exact he.symm
  · apply surjective_of_kernel hA hi hu hρ j hj C hz
    · intro g y
      rw [hC, hJg, hRg, hJg, htw, twice φ haa, hC, map_add]
    · intro y hy
      change C (R y) = 0
      have he : C (R y) = T (C y) := by rw [hC, hR, hC, map_add, ht, add_comm]
      rw [he, hy, map_zero]

end IndexTwo

/-- A stable irreducible unitary representation extends across a component of order two,
and any isometric copy in an irreducible unitary representation upstairs is the whole space. -/
theorem indexTwoExtension : IndexTwoExtensionStatement.{u,v,w,s} := by
  intro G _ _ _ A _ _ _ a ha hA φ _ π hi hu hstable
  have haa : a * a = 1 :=
    (hA (a * a)).resolve_right fun h => ha (mul_left_cancel (h.trans (mul_one a).symm))
  obtain ⟨U, hU⟩ := hstable
  obtain ⟨T, ht, htw, htu⟩ := IndexTwo.normalize haa hi hu U hU
  refine ⟨IndexTwo.extend ha hA haa hi hu T ht htw htu, ?_⟩
  intro ρ hρ huρ j hj
  exact IndexTwo.surjective hA haa hi hu T ht htw hρ huρ j hj

end Langlands.RealReductive
