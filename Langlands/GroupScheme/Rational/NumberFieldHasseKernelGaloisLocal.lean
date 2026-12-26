import Langlands.GroupScheme.Rational.NumberFieldHasseKernelGaloisLevel
import Langlands.GroupScheme.GaloisCocycleScalarExtension
import Mathlib.FieldTheory.Normal.Closure
import Langlands.GroupScheme.GaloisCocycleTowerRecovery
import Langlands.GroupScheme.GaloisCocycleConstruction

/-! # Local triviality from Galois coboundaries over the algebraic closure of a completion -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Opposite
open Langlands.Endoscopy Langlands.Galois
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.NumberFieldHasseKernelGaloisLocal

open NumberFieldHasseKernel GaloisCocycle Langlands.AlgebraicGeometry.PointTopology

section Fixing

variable {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
  [FiniteDimensional F E] [Algebra E (AlgebraicClosure K)]
  [IsScalarTower F E (AlgebraicClosure K)]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

/-- A finite normal extension of `K` inside its algebraic closure containing the image of `E`
and fixing a given point. -/
theorem exists_fixing_field (x : G.affinePoints (CommAlgCat.of F (AlgebraicClosure K))) :
    ∃ M : IntermediateField K (AlgebraicClosure K), FiniteDimensional K M ∧ Normal K M ∧
      (∀ e : E, algebraMap E (AlgebraicClosure K) e ∈ M) ∧
      ∀ σ ∈ M.fixingSubgroup,
        GaloisPoint.conjugate F (AlgebraicClosure K) G (σ.restrictScalars F) x = x := by
  classical
  have : Algebra.FiniteType F (AffineCoordinateRing F G.X) :=
    (affineCoordinate_finiteType_iff F G.X).mpr inferInstance
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := F) (A := AffineCoordinateRing F G.X)
  let φ := GaloisPoint.coordinates F G (AlgebraicClosure K) x
  let b := Module.finBasis F E
  let t : Finset (AlgebraicClosure K) :=
    s.image φ ∪ Finset.univ.image (fun i => algebraMap E (AlgebraicClosure K) (b i))
  let M₁ : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K (t : Set _)
  have : FiniteDimensional K M₁ :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  let M := IntermediateField.normalClosure K M₁ (AlgebraicClosure K)
  have hM₁ : M₁ ≤ M := IntermediateField.le_normalClosure M₁
  have ht : ∀ y ∈ t, y ∈ M := fun y hy => hM₁ (IntermediateField.subset_adjoin K _ hy)
  refine ⟨M, inferInstance, inferInstance, fun e => ?_, fun σ hσ => ?_⟩
  · rw [← b.sum_repr e, map_sum]
    refine M.sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply F K (AlgebraicClosure K)]
    exact M.mul_mem (M.algebraMap_mem _) (ht _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  · apply (GaloisPoint.coordinates F G (AlgebraicClosure K)).injective
    have hφ : ((σ.restrictScalars F).toAlgHom).comp φ = φ := by
      apply AlgHom.ext_of_adjoin_eq_top hs
      intro a ha
      exact hσ ⟨φ a, ht _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))⟩
    ext a
    rw [GaloisPoint.coordinates_conjugate]
    exact congrArg (fun f : AffineCoordinateRing F G.X →ₐ[F] AlgebraicClosure K => f a) hφ

end Fixing

section Points

variable {k L M Ω : Type} [Field k] [Field L] [Field M] [Field Ω] [Algebra k L] [Algebra k M]
  [Algebra k Ω] [Algebra L M] [Algebra M Ω] [Algebra L Ω] [IsScalarTower k L M]
  [IsScalarTower k M Ω] [IsScalarTower k L Ω] [IsScalarTower L M Ω]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]

omit [IsScalarTower k L Ω] in
/-- Extension of points along a tower of fields is transitive. -/
theorem relativeExtend_trans' [IsScalarTower k L Ω] (x : G.affinePoints (CommAlgCat.of k L)) :
    GaloisPoint.relativeExtend k M Ω G (GaloisPoint.relativeExtend k L M G x) =
      GaloisPoint.relativeExtend k L Ω G x := by
  apply (GaloisPoint.coordinates k G Ω).injective
  ext a
  simp only [GaloisPoint.coordinates_relativeExtend]
  exact (IsScalarTower.algebraMap_apply L M Ω _).symm

omit [Algebra k L] [Algebra L M] [Algebra L Ω] [IsScalarTower k L M] [IsScalarTower k L Ω]
  [IsScalarTower L M Ω] in
/-- Extension of points intertwines an automorphism with any extension of it. -/
theorem relativeExtend_conjugate_of_commutes (σ : M ≃ₐ[k] M) (τ : Ω ≃ₐ[k] Ω)
    (h : ∀ m : M, τ (algebraMap M Ω m) = algebraMap M Ω (σ m))
    (y : G.affinePoints (CommAlgCat.of k M)) :
    GaloisPoint.relativeExtend k M Ω G (GaloisPoint.conjugate k M G σ y) =
      GaloisPoint.conjugate k Ω G τ (GaloisPoint.relativeExtend k M Ω G y) := by
  apply (GaloisPoint.coordinates k G Ω).injective
  ext a
  simp only [GaloisPoint.coordinates_relativeExtend, GaloisPoint.coordinates_conjugate]
  exact (h _).symm

end Points

section Converse

variable {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] [CharZero K]
  [FiniteDimensional F E] [IsGalois F E] [Algebra E (AlgebraicClosure K)]
  [IsScalarTower F E (AlgebraicClosure K)]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

/-- **Galois coboundaries give local triviality.** If the values of a finite-level cocycle,
restricted to the automorphisms of the algebraic closure of `K` and extended to points over it,
are a Galois coboundary, the cocycle becomes trivial over `K`. -/
theorem isTrivial_of_galois (θ : Cocycle G (cover F E))
    (x : G.affinePoints (CommAlgCat.of F (AlgebraicClosure K)))
    (hx : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      GaloisPoint.relativeExtend F E (AlgebraicClosure K) G
          (value θ ((σ.restrictScalars F).restrictNormal E)) =
        x * (GaloisPoint.conjugate F (AlgebraicClosure K) G (σ.restrictScalars F) x)⁻¹) :
    (θ.baseChangePullback (Spec.algebraMap F K)).IsTrivial := by
  obtain ⟨M, hMf, hMn, hEM, hfix⟩ := exists_fixing_field (E := E) x
  have : IsGalois K M := IsGalois.mk
  have : IsScalarTower F M (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun f =>
    IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) f
  let incl : E →+* M := (algebraMap E (AlgebraicClosure K)).codRestrict M hEM
  let _ : Algebra E M := incl.toAlgebra
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun f => Subtype.ext
    (IsScalarTower.algebraMap_apply F E (AlgebraicClosure K) f)
  have : IsScalarTower E M (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsGalois M (AlgebraicClosure K) := IsGalois.mk
  have hfixM : x ∈ GaloisPoint.relativeFixedSubgroup F M (AlgebraicClosure K) G := by
    intro σ
    exact hfix (σ.restrictScalars K) fun m => σ.commutes m
  let xM := GaloisPoint.relativeAlgebraicDescend F M (AlgebraicClosure K) G ⟨x, hfixM⟩
  have hxM : GaloisPoint.relativeExtend F M (AlgebraicClosure K) G xM = x :=
    GaloisPoint.relativeExtend_relativeAlgebraicDescend F M (AlgebraicClosure K) G _
  apply GaloisCocycle.isTrivial_baseChange_of_scalarExtension (K := K) (M := M)
  rw [isTrivial_iff]
  refine ⟨(scalarExtensionPointsEquiv (K := K) (M := M) G).symm xM, fun σ => ?_⟩
  apply (scalarExtensionPointsEquiv (K := K) (M := M) G).injective
  rw [value_scalarExtension, map_mul, map_inv, scalarExtensionPointsEquiv_conjugate,
    MulEquiv.apply_symm_apply]
  apply GaloisPoint.relativeExtend_injective F M (AlgebraicClosure K) G
  let σΩ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ.liftNormal (AlgebraicClosure K)
  have hlift : ∀ m : M, σΩ (algebraMap M (AlgebraicClosure K) m) =
      algebraMap M (AlgebraicClosure K) (σ m) := AlgEquiv.liftNormal_commutes σ _
  have hres : (σΩ.restrictScalars F).restrictNormal E = (σ.restrictScalars F).restrictNormal E := by
    refine AlgEquiv.ext fun e => ?_
    apply (algebraMap E M).injective
    apply (algebraMap M (AlgebraicClosure K)).injective
    rw [AlgEquiv.restrictNormal_commutes, ← IsScalarTower.algebraMap_apply,
      AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalars_apply,
      IsScalarTower.algebraMap_apply E M (AlgebraicClosure K), AlgEquiv.restrictScalars_apply, hlift]
  rw [relativeExtend_trans', map_mul, map_inv, hxM]
  change _ = x * (GaloisPoint.relativeExtend F M (AlgebraicClosure K) G
    (GaloisPoint.conjugate F M G (σ.restrictScalars F) xM))⁻¹
  rw [relativeExtend_conjugate_of_commutes (σ.restrictScalars F) (σΩ.restrictScalars F)
    (fun m => hlift m), hxM, ← hres]
  exact hx σΩ

end Converse

section Surjective

open NumberFieldHasseKernelGaloisLevel

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- A locally constant cocycle is trivial on the fixing subgroup of a finite Galois
subextension. -/
theorem exists_level_of_isLocallyConstant
    (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints G))
    (hz : IsLocallyConstant z.val) :
    ∃ (E : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F E)
      (_ : IsGalois F E), ∀ σ : Gal(AlgebraicClosure F/F), σ.restrictNormal E = 1 → z.val σ = 1 := by
  have h1 : z.val 1 = 1 := by
    have h := z.2 1 1
    rw [one_mul, one_smul] at h
    exact (mul_eq_left.mp h.symm)
  have hopen : IsOpen {σ : Gal(AlgebraicClosure F/F) | z.val σ = 1} := hz.isOpen_fiber 1
  obtain ⟨E, hEf, hEn, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal F
    (AlgebraicClosure F) _).mp (hopen.mem_nhds h1)
  have : IsGalois F E := IsGalois.mk
  refine ⟨E, hEf, inferInstance, fun σ hσ => hE ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have h := AlgEquiv.restrictNormal_commutes σ E ⟨x, hx⟩
  rw [hσ] at h
  exact h.symm

/-- Every automorphism of the algebraic closure of an algebraically closed field is trivial. -/
theorem eq_one_of_isAlgClosed {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : σ = 1 := by
  refine AlgEquiv.ext fun y => ?_
  obtain ⟨k, rfl⟩ := IsSepClosed.algebraMap_surjective (k := K) (K := AlgebraicClosure K) y
  exact σ.commutes k

end Surjective

end Langlands.GroupScheme.NumberFieldHasseKernelGaloisLocal
