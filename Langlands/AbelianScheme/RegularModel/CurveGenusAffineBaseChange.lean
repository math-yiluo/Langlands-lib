import Mathlib.LinearAlgebra.TensorProduct.Free
import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.AffineMorphism
import WeilConjectures.AlgebraicGeometry.Cohomology.EulerChar
import WeilConjectures.AlgebraicGeometry.Cohomology.FlatCohomologySeparated
import WeilConjectures.AlgebraicGeometry.Modules.PullbackUnit
import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-! # Arithmetic genus over a finite scalar algebra -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

private theorem scalarMap_comp_spec_algebraMap
    (L B : Type u) [Field L] [CommRing B] [Algebra L B]
    {X : Scheme.{u}} (q : X ⟶ Spec (.of B)) (a : L) :
    ((Scheme.ΓSpecIso (.of L)).inv ≫ (q ≫ Spec.algebraMap L B).appTop).hom a =
      ((Scheme.ΓSpecIso (.of B)).inv ≫ q.appTop).hom (algebraMap L B a) := by
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap L B))
  change CommRingCat.ofHom (algebraMap L B) ≫ (Scheme.ΓSpecIso (.of B)).inv =
    (Scheme.ΓSpecIso (.of L)).inv ≫ (Spec.algebraMap L B).appTop at h
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← h, Category.assoc]
  rfl

/-- Composing the structure map with a map of spectrum fields restricts scalars
on the first cohomology of the structure sheaf. -/
theorem arithmeticGenus_comp_spec_algebraMap
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of κ)) :
    let p : C.Over (Spec (.of k)) := ⟨f ≫ Spec.algebraMap k κ⟩
    let q : C.Over (Spec (.of κ)) := ⟨f⟩
    letI := p
    letI := q
    Scheme.arithmeticGenus k C = Module.finrank k κ * Scheme.arithmeticGenus κ C := by
  let : C.Over (Spec (.of k)) := ⟨f ≫ Spec.algebraMap k κ⟩
  let : C.Over (Spec (.of κ)) := ⟨f⟩
  let O : C.Modules := SheafOfModules.unit C.ringCatSheaf
  let : IsScalarTower k κ (O.H 1) := IsScalarTower.of_algebraMap_smul fun a x ↦ by
    rw [smul_H_eq_globalSectionsRingHom_smul κ O, smul_H_eq_globalSectionsRingHom_smul k O]
    exact congrArg (· • x) (scalarMap_comp_spec_algebraMap k κ f a).symm
  exact (Module.finrank_mul_finrank k κ (O.H 1)).symm

/-- After base change from `κ` to a finite-dimensional algebra `B` over `L`, the
arithmetic genus over `L` is the genus over `κ` multiplied by the dimension of
`B` over `L`. The two homomorphisms into `B` supply its two scalar actions. -/
theorem arithmeticGenus_pullback_of_affine_algebra
    (κ L B : Type u) [Field κ] [Field L] [CommRing B] [Algebra κ B] [Algebra L B]
    [Module.Finite L B] {C : Scheme.{u}} (f : C ⟶ Spec (.of κ)) [IsProper f] :
    let X := pullback f (Spec.algebraMap κ B)
    let : X.Over (Spec (.of L)) := ⟨pullback.snd f (Spec.algebraMap κ B) ≫ Spec.algebraMap L B⟩
    let : C.Over (Spec (.of κ)) := ⟨f⟩
    Scheme.arithmeticGenus L X = Module.finrank L B * Scheme.arithmeticGenus κ C := by
  classical
  let X := baseChangedScheme (S := B) f
  let q := baseChangeSnd (S := B) f
  let a := baseChangeFst (S := B) f
  let : X.Over (Spec (.of L)) := ⟨q ≫ Spec.algebraMap L B⟩
  let : C.Over (Spec (.of κ)) := ⟨f⟩
  let : IsProper (C ↘ Spec (.of κ)) := inferInstanceAs (IsProper f)
  let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace f
  let O : C.Modules := SheafOfModules.unit C.ringCatSheaf
  let N := baseChangedModule (S := B) f O
  let U := HOver f O 1
  let V := HOver q N 1
  let : Module L V := Module.compHom V (algebraMap L B)
  let : IsScalarTower L B V := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : O.IsQuasicoherent := SheafOfModules.isQuasicoherent_unit (R := C.ringCatSheaf)
  let : SheafOfModules.IsInvertible.{u, u, u} O :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u} (R := C.ringCatSheaf)
  have : O.IsFiniteLocallyFree := SheafOfModules.IsInvertible.isFiniteLocallyFree O
  have : O.IsFinitePresentation := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation O
  have : ∀ i, FiniteDimensional κ (O.H i) :=
    Scheme.Modules.finiteDimensional_H_of_isProper (k := κ) O
  let : Module.Finite κ U := inferInstanceAs (Module.Finite κ (O.H 1))
  let e : B ⊗[κ] U ≃ₗ[B] V :=
    LinearEquiv.ofBijective (H.baseChange (S := B) f O 1)
      (H.baseChange_bijective_of_isSeparated f O 1)
  let b := Module.finBasis κ U
  let eB := Algebra.TensorProduct.equivPiOfFiniteBasis B b
  let eL : V ≃ₗ[L] (Fin (Module.finrank κ U) → B) :=
    (e.symm.trans eB).restrictScalars L
  let eV : V ≃ₗ[L] N.H 1 :=
    { AddEquiv.refl V with
      map_smul' := fun c x ↦ by
        let x' : N.H 1 := x
        change ((Scheme.ΓSpecIso (.of B)).inv ≫ q.appTop).hom (algebraMap L B c) • x' =
          ((Scheme.ΓSpecIso (.of L)).inv ≫ (q ≫ Spec.algebraMap L B).appTop).hom c • x'
        rw [scalarMap_comp_spec_algebraMap] }
  have h := eV.symm.trans eL |>.finrank_eq
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.mul_comm] at h
  change Scheme.Modules.finrankH L (SheafOfModules.unit X.ringCatSheaf) 1 =
    Module.finrank L B * Module.finrank κ U
  exact (Scheme.Modules.finrankH_congr L (Scheme.Modules.pullbackObjUnitIso a).symm 1).trans h

end Langlands.AbelianScheme
