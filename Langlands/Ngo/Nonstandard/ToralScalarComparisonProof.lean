import Langlands.Ngo.Nonstandard.ToralNaturality

/-! # Comparison of paired toral algebras under extension of scalars -/

open Langlands.Endoscopy.Nonstandard
open scoped TensorProduct

namespace Langlands.Ngo.Nonstandard

/-- It suffices to compare algebra maps on linear forms from the lattice intersection
when the second index is invertible in the target. -/
theorem toralAlgHom_ext_of_intersection {A B : BasedDatum} (ψ : Isogeny A B)
    {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]
    (hm : IsUnit (secondIndex ψ : D)) {f g : toralAlgebra R B.X →ₐ[R] D}
    (h : ∀ (x : B.X) (y : A.X), ψ.pull (ratMap B.X x) = ratMap A.X y →
      f (toralLinear R x) = g (toralLinear R x)) : f = g := by
  apply toralAlgHom_ext
  intro x
  have hx : ψ.pull (ratMap B.X x) ∈ secondLattice ψ := ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := (firstLattice A).nsmul_relIndex_mem hx
  have hxy : ψ.pull (ratMap B.X (secondIndex ψ • x)) = ratMap A.X y := by
    rw [map_nsmul, map_nsmul]
    exact hy.symm
  apply hm.smul_left_cancel.mp
  simpa only [toralLinear, TensorProduct.tmul_smul, map_nsmul, Nat.cast_smul_eq_nsmul]
    using h _ _ hxy

/-- Both comparisons commute with change of coefficients when the second index
becomes a unit in the new ring. -/
theorem toralScalarComparison.{r,s,i,x,y,j,z,w}
    {A : BasedDatum.{i,x,y}} {B : BasedDatum.{j,z,w}} (ψ : Isogeny A B)
    (R : Type r) (S : Type s) [CommRing R] [CommRing S] [Algebra R S] :
    ToralScalarComparisonStatement ψ R S := by
  intro hm t c t' c' ht hc ht' hc'
  let _ := Algebra.compHom (toralAlgebra S A.X) (algebraMap R S)
  let f : toralAlgebra R B.X →ₐ[R] toralAlgebra S A.X :=
    { (toralScalarMap R S A.X).comp t.toAlgHom.toRingHom with
      commutes' := fun r => by
        change toralScalarMap R S A.X (t (algebraMap R _ r)) = _
        rw [t.commutes]
        exact toralScalarMap_algebraMap R S A.X r }
  let g : toralAlgebra R B.X →ₐ[R] toralAlgebra S A.X :=
    { t'.toAlgHom.toRingHom.comp (toralScalarMap R S B.X) with
      commutes' := fun r => by
        change t' (toralScalarMap R S B.X (algebraMap R _ r)) = _
        rw [toralScalarMap_algebraMap]
        exact t'.commutes (algebraMap R S r) }
  have he : f = g := by
    apply toralAlgHom_ext_of_intersection ψ (by simpa using hm.map (algebraMap S _))
    intro x y hxy
    change toralScalarMap R S A.X (t (toralLinear R x)) =
      t' (toralScalarMap R S B.X (toralLinear R x))
    rw [ht x y hxy, toralScalarMap_linear, toralScalarMap_linear, ht' x y hxy]
  refine ⟨DFunLike.congr_fun he, fun a => Subtype.ext ?_⟩
  change toralScalarMap R S A.X (c a).val = (c' (invariantScalarMap R S B.datum a)).val
  rw [hc, hc']
  exact DFunLike.congr_fun he a.val

end Langlands.Ngo.Nonstandard
