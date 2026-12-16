import Langlands.Ngo.Nonstandard.ToralComparison
import Langlands.Ngo.Nonstandard.CharacterComparisonProof
import Langlands.Ngo.Nonstandard.WeylComparisonProof

/-! # Paired toral functions and their Weyl invariants -/

open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

variable {A B : BasedDatum} {ψ : Isogeny A B} {R : Type*} [CommRing R]

private theorem exists_toralEquiv {e : (R ⊗[ℤ] B.X) ≃ₗ[R] (R ⊗[ℤ] A.X)}
    (he : IdentifiesCharacters ψ e) :
    ∃ t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X, IdentifiesLinear ψ t := by
  let f := SymmetricAlgebra.lift ((SymmetricAlgebra.ι R _).comp e.toLinearMap)
  let g := SymmetricAlgebra.lift ((SymmetricAlgebra.ι R _).comp e.symm.toLinearMap)
  have hfg : f.comp g = AlgHom.id R _ := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro x
    change f (g (SymmetricAlgebra.ι R _ x)) = SymmetricAlgebra.ι R _ x
    simp [f, g]
  have hgf : g.comp f = AlgHom.id R _ := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro x
    change g (f (SymmetricAlgebra.ι R _ x)) = SymmetricAlgebra.ι R _ x
    simp [f, g]
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, ?_⟩
  intro x y hxy
  change f (toralLinear R x) = toralLinear R y
  simp [f, toralLinear, he x y hxy]

private theorem toralLinear_nsmul {X : Type*} [AddCommGroup X] (R : Type*) [CommRing R]
    (n : ℕ) (x : X) : toralLinear R (n • x) = n • toralLinear R x := by
  unfold toralLinear
  rw [← map_nsmul]
  exact congrArg (SymmetricAlgebra.ι R _) (map_nsmul (TensorProduct.mk ℤ R X 1) n x)

/-- Agreement on the intersection suffices since the second index clears every character. -/
private theorem ext_on_intersection (h₂ : IsUnit (secondIndex ψ : R))
    {f g : toralAlgebra R B.X →ₐ[R] toralAlgebra R A.X}
    (h : ∀ (x : B.X) (y : A.X), ψ.pull (ratMap B.X x) = ratMap A.X y →
      f (toralLinear R x) = g (toralLinear R x)) : f = g := by
  apply toralAlgHom_ext
  intro x
  have hx : ψ.pull (ratMap B.X x) ∈ secondLattice ψ := ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := (firstLattice A).nsmul_relIndex_mem hx
  have hxy : ψ.pull (ratMap B.X (secondIndex ψ • x)) = ratMap A.X y := by
    rw [map_nsmul, map_nsmul]
    exact hy.symm
  apply h₂.smul_left_cancel.mp
  simpa only [Nat.cast_smul_eq_nsmul, toralLinear_nsmul, map_nsmul] using h _ _ hxy

/-- Compatible integral endomorphisms commute with the comparison on functions. -/
theorem IdentifiesLinear.naturality {t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X}
    (ht : IdentifiesLinear ψ t) (h₂ : IsUnit (secondIndex ψ : R))
    (u : A.X →ₗ[ℤ] A.X) (v : B.X →ₗ[ℤ] B.X) (huv : CompatibleSquare ψ ψ u v)
    (f : toralAlgebra R B.X) : toralMap R u (t f) = t (toralMap R v f) := by
  suffices (toralMap R u).comp t.toAlgHom = t.toAlgHom.comp (toralMap R v) from
    DFunLike.congr_fun this f
  apply ext_on_intersection h₂
  intro x y hxy
  have h' := huv (ratMap B.X x)
  rw [hxy] at h'
  have hvu : ψ.pull (ratMap B.X (v x)) = ratMap A.X (u y) := h'.symm
  change toralMap R u (t (toralLinear R x)) = t (toralMap R v (toralLinear R x))
  rw [ht _ _ hxy, toralMap_linear, toralMap_linear, ht _ _ hvu]

private theorem map_invariants (t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X)
    (e : A.datum.weylGroup ≃* B.datum.weylGroup)
    (h : ∀ w f, toralAction R A.datum w (t f) = t (toralAction R B.datum (e w) f)) :
    (toralInvariants R B.datum).map t.toAlgHom = toralInvariants R A.datum := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩ w
    exact (h w f).trans (congrArg t (hf (e w)))
  · intro g hg
    refine ⟨t.symm g, ?_, t.apply_symm_apply g⟩
    intro w'
    obtain ⟨w, rfl⟩ := e.surjective w'
    apply t.injective
    rw [← h, t.apply_symm_apply]
    exact hg w

/-- The split comparison on polynomial functions and Weyl invariants of Ngô, Lemma 1.12.6. -/
theorem toralComparison {A B : BasedDatum} (ψ : Isogeny A B) (R : Type*) [CommRing R] :
    ToralComparisonStatement ψ R := by
  intro h₁ h₂
  constructor
  · obtain ⟨e, he, _⟩ := characterComparison ψ R h₁ h₂
    obtain ⟨t, ht⟩ := exists_toralEquiv he
    refine ⟨t, ht, ?_⟩
    intro s hs
    apply AlgEquiv.coe_toAlgHom_injective
    exact ext_on_intersection h₂ fun x y hxy => (hs x y hxy).trans (ht x y hxy).symm
  · intro t ht
    refine ⟨ht.naturality h₂, ?_⟩
    obtain ⟨e, he, _⟩ := weylComparison ψ
    have im := map_invariants t e fun w => ht.naturality h₂
      w.val.weightEquiv.toLinearMap (e w).val.weightEquiv.toLinearMap (he w)
    refine ⟨(t.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ im), fun _ => rfl, ?_⟩
    intro c hc
    exact AlgEquiv.ext fun f => Subtype.ext (hc f)

end Langlands.Ngo.Nonstandard
