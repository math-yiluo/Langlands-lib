import Langlands.Shimura.Unitary.KottwitzRelativeScalars

/-! # Integral elements detected by a separating family of geometric evaluations -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzLocal
open KottwitzUnramified KottwitzDual
attribute [local instance] splitGeometricBaseAlgebra
variable {p : ℕ} [Fact p.Prime]

/-- Regard a geometric evaluation of a field factor as a p-adic embedding. -/
def chartFactorEmbedding {S : Type*} [Field S] [Algebra (BaseField p) S]
    [Module.Finite (BaseField p) S] (e : S →ₐ[BaseField p] PadicAlgCl p) :
    (chartFactorField p S).Carrier →ₐ[ℚ_[p]] PadicAlgCl p where
  toRingHom := e.toRingHom
  commutes' a := by
    refine (e.commutes ((baseFieldEquiv p).symm a)).trans ?_
    change algebraMap ℚ_[p] (PadicAlgCl p) (baseFieldEquiv p ((baseFieldEquiv p).symm a)) = _
    rw [AlgEquiv.apply_symm_apply]

theorem chartFactorEmbedding_integral {S : Type*} [Field S] [Algebra (BaseField p) S]
    [Module.Finite (BaseField p) S] (e : S →ₐ[BaseField p] PadicAlgCl p) (x : S) :
    e x ∈ geometricIntegers p ↔ x ∈ (chartFactorData p S).Integers := by
  change chartFactorEmbedding e x ∈ geometricIntegers p ↔ _
  rw [mem_geometricIntegers_iff_norm_le_one, norm_padicAlgHom_eq (chartFactorField p S) (chartFactorEmbedding e) x]
  exact (chartFactorField p S).canonicalTopologicalData.canonicalNorm_le_one_iff_mem_integers x

theorem chart_integral_iff {I T : Type*} [Finite I] {J : I → Type*} [∀ i, Finite (J i)]
    (B : ∀ i, J i → Type*) [∀ i j, Field (B i j)] [∀ i j, Algebra (BaseField p) (B i j)]
    [∀ i j, Module.Finite (BaseField p) (B i j)]
    (e : T → (∀ i j, B i j) →ₐ[BaseField p] PadicAlgCl p)
    (he : Function.Injective fun x t => e t x) (x : ∀ i j, B i j) :
    (∀ t, e t x ∈ geometricIntegers p) ↔ ∀ i j, x i j ∈ (chartFactorData p (B i j)).Integers := by
  classical
  have h (t : T) : ∃ (i : I) (j : J i) (f : B i j →ₐ[BaseField p] PadicAlgCl p),
      ∀ y, e t y = f (y i j) := by
    obtain ⟨i,g,hg⟩ := exists_component_evaluation (e t).toRingHom
    obtain ⟨j,f,hf⟩ := exists_component_evaluation g
    have H (y) : e t y = f (y i j) := (hg y).trans (hf (y i))
    let F : B i j →ₐ[BaseField p] PadicAlgCl p :=
      { f with commutes' := fun a => (H (algebraMap (BaseField p) _ a)).symm.trans ((e t).commutes a) }
    exact ⟨i,j,F,H⟩
  constructor
  · intro hx i j
    let y : ∀ i j, B i j := Pi.single i (Pi.single j 1)
    have hy : y ≠ 0 := by
      intro hy
      have hh := congrFun (congrFun hy i) j
      simp [y] at hh
    obtain ⟨t,ht⟩ : ∃ t, e t y ≠ 0 := by
      by_contra! h0
      exact hy (he (funext fun t => (h0 t).trans (map_zero _).symm))
    obtain ⟨k,l,f,hf⟩ := h t
    rw [hf] at ht
    have hki : k = i := by
      by_contra hk
      exact ht (by simp [y,Pi.single_eq_of_ne hk])
    subst k
    have hlj : l = j := by
      by_contra hl
      exact ht (by simp [y,Pi.single_eq_of_ne hl])
    subst l
    exact (chartFactorEmbedding_integral f _).mp (hf x ▸ hx t)
  · intro hx t
    obtain ⟨i,j,f,hf⟩ := h t
    rw [hf]
    exact (chartFactorEmbedding_integral f _).mpr (hx i j)

end Langlands.Shimura.KottwitzLocal
