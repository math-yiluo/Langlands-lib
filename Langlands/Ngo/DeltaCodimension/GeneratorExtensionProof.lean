import Langlands.Ngo.DeltaCodimension.GeneratorExtension
import Langlands.Ngo.ToralScalarExtensionProof
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # Field extension of homogeneous toral generators -/

set_option autoImplicit false
noncomputable section

universe u v w z t

namespace Langlands.Ngo.DeltaCodimension

/-- A scalar map between polynomially presented algebras is determined by the
images of the variables once its restriction to constants is fixed. -/
private theorem map_presentation {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {σ A D : Type*} [CommRing A] [CommRing D]
    [Algebra K A] [Algebra Ω D] (e : MvPolynomial σ K ≃ₐ[K] A)
    (f : MvPolynomial σ Ω ≃ₐ[Ω] D) (m : A →+* D)
    (hc : ∀ r, m (algebraMap K A r) = algebraMap Ω D (algebraMap K Ω r))
    (hx : ∀ i, f (MvPolynomial.X i) = m (e (MvPolynomial.X i))) (p : MvPolynomial σ K) :
    f (MvPolynomial.map (algebraMap K Ω) p) = m (e p) := by
  have h : f.toAlgHom.toRingHom.comp (MvPolynomial.map (algebraMap K Ω)) =
      m.comp e.toAlgHom.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change f (MvPolynomial.map _ (MvPolynomial.C r)) = m (e (MvPolynomial.C r))
      rw [MvPolynomial.map_C]
      change f (algebraMap Ω _ _) = m (e (algebraMap K _ r))
      rw [f.commutes, e.commutes, hc]
    · intro i
      change f (MvPolynomial.map _ (MvPolynomial.X i)) = m (e (MvPolynomial.X i))
      rw [MvPolynomial.map_X, hx]
  exact DFunLike.congr_fun h p

/-- In any lattice basis, extension of toral functions acts on coefficients. -/
theorem toralCoordinates_scalarMap (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    {σ X : Type*} [AddCommGroup X] (B : Module.Basis σ ℤ X) (x : toralAlgebra K X) :
    toralCoordinates Ω B (toralScalarMap K Ω X x) =
      MvPolynomial.map (algebraMap K Ω) (toralCoordinates K B x) := by
  have he := map_presentation (toralCoordinates K B).symm (toralCoordinates Ω B).symm
    (toralScalarMap K Ω X) (toralScalarMap_algebraMap K Ω X)
    (fun i => by
      rw [← toralCoordinates_linear K B i, ← toralCoordinates_linear Ω B i,
        AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, toralScalarMap_linear])
    (toralCoordinates K B x)
  rw [AlgEquiv.symm_apply_apply] at he
  exact (toralCoordinates Ω B).eq_symm_apply.mp he.symm

/-- The specified basic invariants extend with their degrees, and any compatible
presentation intertwines the two coefficient maps. -/
theorem generatorExtension : GeneratorExtensionStatement.{u, v, w, z, t} := by
  intro K Ω _ _ φ ι X Y _ _ _ _ P _ F
  let _ := φ.toAlgebra
  constructor
  · obtain ⟨e, he⟩ := (toralScalarExtension K Ω X ι Y P (Or.inl inferInstance)).2
    let g := (MvPolynomial.algebraTensorAlgEquiv K Ω).symm.trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω) F.equiv).trans e)
    have hg (i : Fin (Module.finrank ℤ X)) :
        g (MvPolynomial.X i) = invariantScalarMap K Ω P (F.equiv (MvPolynomial.X i)) := by
      simp only [g, AlgEquiv.trans_apply, MvPolynomial.algebraTensorAlgEquiv_symm_X]
      exact he _
    have hpoly (B : Module.Basis (Fin (Module.finrank ℤ X)) ℤ X) i :
        toralCoordinates Ω B (g (MvPolynomial.X i)).val = MvPolynomial.map φ (F.polynomial B i) := by
      rw [hg]
      exact toralCoordinates_scalarMap K Ω B _
    refine ⟨⟨g, F.degree, F.positive, ?_⟩, hpoly, rfl⟩
    intro B i
    rw [hpoly]
    exact (F.homogeneous B i).map φ
  · intro G hG p
    refine map_presentation F.equiv G.equiv (invariantScalarMap K Ω P)
      (fun r => Subtype.ext (toralScalarMap_algebraMap K Ω X r)) ?_ p
    intro i
    let B := Module.finBasis ℤ X
    apply Subtype.ext
    apply (toralCoordinates Ω B).injective
    exact (hG B i).trans (toralCoordinates_scalarMap K Ω B _).symm

end Langlands.Ngo.DeltaCodimension
