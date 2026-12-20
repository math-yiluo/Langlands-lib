import Langlands.Ngo.Hitchin.SectionSpace

/-! # Representability of the linear section functor -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open Langlands.Scheme.Modules Langlands.AlgebraicGeometry.Modules.DerivedSections
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

universe u

namespace Langlands.Ngo.Hitchin

open SectionCoordinates

/-- A choice of finite bases of global sections gives coordinates on the entire
section functor, by pulling back one universal family of linear combinations. -/
private theorem represents_of_basis {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] {C : Over X.left}
    {ι : Type u} {E : ι → X.left.Modules} [∀ i, (E i).IsQuasicoherent]
    (L : LinearStructure C E) (J : ι → Type u) [∀ i, Fintype (J i)]
    (b : ∀ i, Module.Basis (J i) k ((relativeGlobalSections X.hom).obj (E i))) :
    Nonempty ((schemeYoneda _).obj (target J (Spec (CommRingCat.of k))) ≅ base X C) := by
  let B := Spec (CommRingCat.of k)
  let A := target J B
  let σ : Parameter X C A := (L.equiv (family X A)).symm fun i =>
    combination (E i) (b i) (family X A).hom (projection X A)
      (fun j => AffineSpace.coord B (Sigma.mk i j))
  let Φ : (schemeYoneda B).obj A ⟶ base X C :=
    uliftYonedaEquiv.symm ((parameterEquiv X C A).symm σ)
  have : IsIso Φ := by
    apply LineHom.isIso_of_bijective_affine ((schemeSheaf B).obj A).property
      (baseSheaf X C).property
    intro S hS
    let d := Equiv.piCongrRight fun i => Equiv.ofBijective _
      (combination_bijective X.hom (E i) (b i) (family X S).hom (projection X S)
        (IsPullback.of_hasPullback S.hom X.hom).flip)
    have h : (fun a : S ⟶ A => (Over.pullback X.hom).map a ≫ σ) =
        ((targetCoords J S).trans d).trans (L.equiv (family X S)).symm := by
      funext a
      apply (L.equiv (family X S)).injective
      rw [Equiv.trans_apply, Equiv.apply_symm_apply]
      funext i
      unfold σ
      rw [L.natural, Equiv.apply_symm_apply]
      exact combination_natural (E i) ((Over.pullback X.hom).map a) (projection X A)
        (projection X S) a.left (family_isPullback X a).w (b i)
        (fun j => AffineSpace.coord B (Sigma.mk i j))
    have hb : Function.Bijective (fun a : S ⟶ A => (Over.pullback X.hom).map a ≫ σ) := by
      rw [h]
      exact Equiv.bijective _
    exact (parameterEquiv X C S).symm.bijective.comp (hb.comp Equiv.ulift.bijective)
  exact ⟨asIso Φ⟩

/-- For coherent linear coefficients on a proper scheme over a field, a finite
dimensional affine space represents the section functor. -/
theorem sectionSpace : SectionSpaceStatement.{u} := by
  intro k _ X _ C ι _ E hE hfin L
  have : ∀ i, Module.Finite k ((relativeGlobalSections X.hom).obj (E i)) :=
    fun i => finite_sections X.hom (E i) (hfin i)
  let J := fun i => Module.Free.ChooseBasisIndex k ((relativeGlobalSections X.hom).obj (E i))
  refine ⟨Σ i, J i, inferInstance, ?_, ?_, represents_of_basis X L J (fun i =>
    Module.Free.chooseBasis k ((relativeGlobalSections X.hom).obj (E i)))⟩
  · exact inferInstanceAs (LocallyOfFiniteType (𝔸(Σ i, J i; Spec (CommRingCat.of k)) ↘ _))
  · exact inferInstanceAs (QuasiCompact (𝔸(Σ i, J i; Spec (CommRingCat.of k)) ↘ _))

end Langlands.Ngo.Hitchin
