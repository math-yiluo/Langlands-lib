import Langlands.Ngo.Nonstandard.DenominatorProof

/-! # Comparison of paired characters over rings inverting the lattice indices -/

open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

private theorem tmul_nsmul_cast {R X : Type*} [CommRing R] [AddCommGroup X]
    (r : R) (n : ℕ) (x : X) : r ⊗ₜ[ℤ] (n • x) = (n : R) • (r ⊗ₜ[ℤ] x) := by
  rw [Nat.cast_smul_eq_nsmul]
  exact map_nsmul (TensorProduct.mk ℤ R X r) n x

/-- The second index alone suffices to determine the comparison on generators. -/
theorem IdentifiesCharacters.unique {A B : BasedDatum} {ψ : Isogeny A B}
    {R : Type*} [CommRing R] {e e' : (R ⊗[ℤ] B.X) ≃ₗ[R] (R ⊗[ℤ] A.X)}
    (he : IdentifiesCharacters ψ e) (he' : IdentifiesCharacters ψ e')
    (h₂ : IsUnit (secondIndex ψ : R)) : e = e' := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro r x
  have hx : ψ.pull (ratMap B.X x) ∈ secondLattice ψ := ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := (firstLattice A).nsmul_relIndex_mem hx
  have hxy : ψ.pull (ratMap B.X (secondIndex ψ • x)) = ratMap A.X y := by
    rw [map_nsmul, map_nsmul]
    exact hy.symm
  change e (r ⊗ₜ[ℤ] x) = e' (r ⊗ₜ[ℤ] x)
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul]
  apply congrArg (r • ·)
  apply h₂.smul_left_cancel.mp
  rw [← map_smul, ← map_smul, ← tmul_nsmul_cast, he _ _ hxy, he' _ _ hxy]

private theorem scaled_baseChange_comp {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {R : Type*} [CommRing R] {u : R} {n : ℕ} (hu : u * (n : R) = 1)
    (f : X →ₗ[ℤ] Y) (g : Y →ₗ[ℤ] X) (hfg : ∀ y, f (g y) = n • n • y) :
    (u • f.baseChange R).comp (u • g.baseChange R) = LinearMap.id := by
  have cancel (z : R ⊗[ℤ] Y) : u • (n : R) • z = z := by rw [← mul_smul, hu, one_smul]
  apply TensorProduct.AlgebraTensorModule.ext
  intro r y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    LinearMap.baseChange_tmul, hfg, tmul_nsmul_cast, cancel]

/-- The normalized base change of the cleared pullback is the unique comparison
that agrees on characters representing the same rational vector. -/
theorem characterComparison {A B : BasedDatum} (ψ : Isogeny A B) (R : Type*) [CommRing R] :
    CharacterComparisonStatement ψ R := by
  intro h₁ h₂
  let n := firstIndex ψ * secondIndex ψ
  have hn : IsUnit (n : R) := by
    unfold n
    rw [Nat.cast_mul]
    exact h₁.mul h₂
  obtain ⟨u, hu⟩ := hn.exists_left_inv
  obtain ⟨f, g, hf, hg⟩ := clearedCharacterMaps ψ
  have hfg (y : A.X) : f (g y) = n • n • y := by
    apply characterRatMap_injective A
    rw [hf, hg, map_nsmul, LinearEquiv.apply_symm_apply, map_nsmul, map_nsmul]
  have hgf (x : B.X) : g (f x) = n • n • x := by
    apply characterRatMap_injective B
    rw [hg, hf, map_nsmul, LinearEquiv.symm_apply_apply, map_nsmul, map_nsmul]
  let e : (R ⊗[ℤ] B.X) ≃ₗ[R] (R ⊗[ℤ] A.X) :=
    LinearEquiv.ofLinearMap (u • f.baseChange R) (u • g.baseChange R)
      (scaled_baseChange_comp hu f g hfg) (scaled_baseChange_comp hu g f hgf)
  have he : IdentifiesCharacters ψ e := by
    intro x y hxy
    have h : f x = n • y := by
      apply characterRatMap_injective A
      rw [hf, hxy, map_nsmul]
    change u • ((1 : R) ⊗ₜ[ℤ] f x) = (1 : R) ⊗ₜ[ℤ] y
    rw [h, tmul_nsmul_cast, ← mul_smul, hu, one_smul]
  exact ⟨e, he, fun _ he' => he'.unique he h₂⟩

end Langlands.Ngo.Nonstandard
