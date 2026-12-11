import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Determinants on invariant subspaces

Three determinant identities for an endomorphism of a finite-dimensional vector space:
multiplicativity over a direct sum of two invariant subspaces, the square formula for a
subspace and its image under an injective commuting map, and the equality of the
determinants of two endomorphisms that are adjoint for a nondegenerate pairing. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [FiniteDimensional F V] in
/-- The determinant of a restriction only depends on the subspace. -/
theorem det_restrict_congr (f : V →ₗ[F] V) {A B : Submodule F V} (hAB : A = B)
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ x ∈ B, f x ∈ B) :
    LinearMap.det (f.restrict hA) = LinearMap.det (f.restrict hB) := by
  subst hAB
  rfl

omit [FiniteDimensional F V] in
/-- The determinant of the restriction to the whole space. -/
theorem det_restrict_top (f : V →ₗ[F] V) (h : ∀ x ∈ (⊤ : Submodule F V), f x ∈ (⊤ : Submodule F V)) :
    LinearMap.det (f.restrict h) = LinearMap.det f := by
  let e : (⊤ : Submodule F V) ≃ₗ[F] V := Submodule.topEquiv
  have : f.restrict h = (e.symm : V →ₗ[F] (⊤ : Submodule F V)) ∘ₗ f ∘ₗ (e : _ →ₗ[F] V) := by
    ext x
    rfl
  rw [this]
  exact LinearMap.det_conj f e.symm

/-- The sum map of two disjoint subspaces onto their supremum, as a linear equivalence. -/
def supEquivOfDisjoint {A B : Submodule F V} (hAB : Disjoint A B) :
    (A × B) ≃ₗ[F] (A ⊔ B : Submodule F V) :=
  LinearEquiv.ofBijective
    ((Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right))
    (by
      constructor
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        rintro ⟨a, b⟩ hab
        have h : (a : V) + (b : V) = 0 := congrArg Subtype.val hab
        have ha : (a : V) ∈ B := by
          rw [eq_neg_of_add_eq_zero_left h]
          exact B.neg_mem b.property
        have ha0 : (a : V) = 0 := (Submodule.disjoint_def.mp hAB) _ a.property ha
        have hb0 : (b : V) = 0 := by rw [ha0, zero_add] at h; exact h
        ext <;> simp [ha0, hb0]
      · rintro ⟨y, hy⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)

omit [FiniteDimensional F V] in
@[simp] theorem supEquivOfDisjoint_apply {A B : Submodule F V} (hAB : Disjoint A B)
    (p : A × B) : (supEquivOfDisjoint hAB p : V) = p.1 + p.2 := rfl

/-- The determinant is multiplicative over a direct sum of two invariant subspaces. -/
theorem det_restrict_sup (f : V →ₗ[F] V) {A B : Submodule F V} (hAB : Disjoint A B)
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ x ∈ B, f x ∈ B) (hAB' : ∀ x ∈ A ⊔ B, f x ∈ A ⊔ B) :
    LinearMap.det (f.restrict hAB') =
      LinearMap.det (f.restrict hA) * LinearMap.det (f.restrict hB) := by
  let e := supEquivOfDisjoint hAB
  have hc : f.restrict hAB' =
      (e : A × B →ₗ[F] (A ⊔ B : Submodule F V)) ∘ₗ
        (LinearMap.prodMap (f.restrict hA) (f.restrict hB)) ∘ₗ
          (e.symm : (A ⊔ B : Submodule F V) →ₗ[F] A × B) := by
    ext y
    obtain ⟨p, rfl⟩ := e.surjective y
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.coe_restrict_apply]
    change f ((p.1 : V) + (p.2 : V)) = f p.1 + f p.2
    exact map_add f _ _
  rw [hc, LinearMap.det_conj, LinearMap.det_prodMap]

/-- If an injective map `φ` commutes with `f` and `A` is `f`-invariant with `A ∩ φ(A) = 0`,
then the determinant of `f` on `A ⊕ φ(A)` is the square of its determinant on `A`. -/
theorem det_restrict_sup_map (f φ : V →ₗ[F] V) (hφ : Function.Injective φ)
    (hcomm : ∀ x, f (φ x) = φ (f x)) {A : Submodule F V} (hA : ∀ x ∈ A, f x ∈ A)
    (hdisj : Disjoint A (A.map φ)) (h : ∀ x ∈ A ⊔ A.map φ, f x ∈ A ⊔ A.map φ) :
    LinearMap.det (f.restrict h) = LinearMap.det (f.restrict hA) ^ 2 := by
  have hB : ∀ x ∈ A.map φ, f x ∈ A.map φ := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨f a, hA a ha, (hcomm a).symm⟩
  rw [det_restrict_sup f hdisj hA hB h, sq]
  congr 1
  let e : A ≃ₗ[F] A.map φ := Submodule.equivMapOfInjective φ hφ A
  have hc : f.restrict hB =
      (e : A →ₗ[F] A.map φ) ∘ₗ f.restrict hA ∘ₗ (e.symm : A.map φ →ₗ[F] A) := by
    ext y
    obtain ⟨a, rfl⟩ := e.surjective y
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, LinearMap.coe_restrict_apply]
    change f (φ a) = φ (f a)
    exact hcomm a
  rw [hc, LinearMap.det_conj]

/-- Two endomorphisms that are adjoint for a pairing that is nondegenerate on both sides have
the same determinant. -/
theorem det_eq_of_pairing {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (β : V →ₗ[F] W →ₗ[F] F) (hl : ∀ v, (∀ w, β v w = 0) → v = 0)
    (hr : ∀ w, (∀ v, β v w = 0) → w = 0) (S : V →ₗ[F] V) (S' : W →ₗ[F] W)
    (h : ∀ v w, β (S v) w = β v (S' w)) : LinearMap.det S = LinearMap.det S' := by
  have hinjW : Function.Injective β.flip := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    exact hr w fun v => by simpa using LinearMap.congr_fun hw v
  have hinjV : Function.Injective β := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact hl v fun w => by simpa using LinearMap.congr_fun hv w
  have h1 : Module.finrank F W ≤ Module.finrank F V := by
    have := LinearMap.finrank_le_finrank_of_injective hinjW
    rwa [Subspace.dual_finrank_eq] at this
  have h2 : Module.finrank F V ≤ Module.finrank F W := by
    have := LinearMap.finrank_le_finrank_of_injective hinjV
    rwa [Subspace.dual_finrank_eq] at this
  have hfr : Module.finrank F W = Module.finrank F (Module.Dual F V) := by
    rw [Subspace.dual_finrank_eq]
    exact le_antisymm h1 h2
  have hbij : Function.Bijective β.flip :=
    ⟨hinjW, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinjW⟩
  let e : W ≃ₗ[F] Module.Dual F V := LinearEquiv.ofBijective β.flip hbij
  have hc : S' = (e.symm : Module.Dual F V →ₗ[F] W) ∘ₗ S.dualMap ∘ₗ (e : W →ₗ[F] _) := by
    ext w
    apply e.injective
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply]
    ext v
    simp only [e, LinearEquiv.ofBijective_apply, LinearMap.flip_apply,
      LinearMap.dualMap_apply]
    exact (h v w).symm
  have hconj := LinearMap.det_conj S.dualMap e.symm
  rw [LinearEquiv.symm_symm] at hconj
  rw [hc, hconj, LinearMap.det_dualMap]

end Langlands.BaseChange.Unitary
