import Langlands.Geometry.LambdaAdicWeilSheaf

/-!
# Transport of pointwise purity to the Weil sheaf of a lisse reduction system

This file proves `PointwisePurityTransportStatement` of `Langlands.Geometry.LambdaAdicWeilSheaf`
(Deligne, *La conjecture de Weil. II*, §§1.2.1–1.2.2 for weights and punctual purity, §§1.1.7–1.1.14
for Frobenius at points over finite fields and Weil sheaves): if a lisse reduction
system `L` on `X₀` is pointwise pure of weight `w` (`IsPointwisePure`, eigenvalues of the local
Frobenius operators at fixed points of Frobenius lifts on the geometric fibre), and data
`W : WeilSheafData X₀ D L` satisfy the stalk compatibility (S) at closed points
(`WeilSheafData.ClosedPointStalkFrobenius`), then the Weil sheaf of `W` is punctually `ι`-pure of
weight `w` for every `ι : ℚ̄_ℓ →+* ℂ`.

For a closed point `x` of degree `d`, the lift used is the `d`-th power `Φᵈ` of the Frobenius of
the geometric fibre `X̄` and the geometric point is the chosen point `s_x` of `X̄` over `x`, which
`Φᵈ` fixes. An eigenvalue `α` of the Frobenius of the stalk `F.stalk x` is then, by (S) with
`j = d`, an eigenvalue of `stalkOperator`, hence of the extension to `ℚ̄_ℓ` of the local operator
on `K ⊗ lim_n (S_n)_{s_x}`; in finite dimension `ι α` is a root of the characteristic polynomial of
its extension to `ℂ` along `ι`, so pointwise purity makes `ι α` a Weil number of weight `w` for
`|k|ᵈ = |κ(x)|`.
-/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz LambdaAdicRealization EtaleSmoothProperPurity
open Langlands.Shimura.Coefficients Langlands.Cohomology.Weights
open scoped CategoryTheory.Obj TensorProduct

universe u wX wY wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

attribute [-instance] ModuleObjectRingedComparison.coefficientMonoid
attribute [-instance] WeilConjectures.SixFunctors.integralModel_coefficientMonObj

noncomputable local instance (priority := 30000) adicDerived' {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

section Algebra

/-- Eigenvalues pull back along a linear isomorphism `e` intertwining two endomorphisms: if
`e ∘ f = g ∘ e` and `α` is an eigenvalue of `g`, then `α` is an eigenvalue of `f`. -/
theorem hasEigenvalue_of_linearEquiv_comp_eq {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) {f : Module.End R M}
    {g : Module.End R N} (h : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) {α : R}
    (hα : g.HasEigenvalue α) : f.HasEigenvalue α := by
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := e.symm v) ?_
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨e.injective ?_, (LinearEquiv.map_ne_zero_iff e.symm).2 hv.2⟩
  have := LinearMap.congr_fun h (e.symm v)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply] at this
  rw [this, hv.1, map_smul, LinearEquiv.apply_symm_apply]

/-- Change of the field of eigenvalues. Let `A` be an endomorphism of a finite-dimensional
`K`-vector space and `e : K →+* L`, `ι : L →+* C` field homomorphisms. If `α` is an eigenvalue of
`A` extended to `L` along `e`, then `ι α` is an eigenvalue of `A` extended to `C` along `ι ∘ e`:
both extended operators have the characteristic polynomial of `A` mapped to `L`, resp. `C`. -/
theorem hasEigenvalue_baseChange_comp {K L C V : Type*} [Field K] [Field L] [Field C]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (e : K →+* L) (ι : L →+* C)
    (A : Module.End K V) {α : L}
    (hα : letI := e.toAlgebra; Module.End.HasEigenvalue (A.baseChange L) α) :
    letI := (ι.comp e).toAlgebra; Module.End.HasEigenvalue (A.baseChange C) (ι α) := by
  let := e.toAlgebra
  let := (ι.comp e).toAlgebra
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange,
    Polynomial.IsRoot, Polynomial.eval_map] at hα ⊢
  change Polynomial.eval₂ (ι.comp e) (ι α) _ = 0
  rw [← Polynomial.hom_eval₂]
  rw [show Polynomial.eval₂ e α A.charpoly = 0 from hα, map_zero]

/-- A `K`-vector space `V` is finite-dimensional when `L ⊗[K] V` is finite-dimensional over a
field extension `L` of `K` (descent of finiteness along the faithfully flat `K → L`). -/
theorem finiteDimensional_of_baseChange {K L V : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [FiniteDimensional L (L ⊗[K] V)] : FiniteDimensional K V :=
  Module.Finite.of_finite_tensorProduct_of_faithfullyFlat L

/-- `ModuleCat.extendScalars f` of an endomorphism `g` is `g.baseChange S` for the algebra
structure `f.toAlgebra`; this restates an eigenvalue of the former as one of the latter. -/
theorem hasEigenvalue_extendScalars_map {R : Type u} {S : Type} [CommRing R] [Field S]
    (f : R →+* S) {M : ModuleCat.{u} R} (g : M ⟶ M) {α : S}
    (h : Module.End.HasEigenvalue ((ModuleCat.extendScalars f).map g).hom α) :
    letI := f.toAlgebra; Module.End.HasEigenvalue (g.hom.baseChange S) α :=
  h

/-- `ModuleCat.extendScalars f` of a module `M` is `S ⊗[R] M` for the algebra structure
`f.toAlgebra`; this restates finite-dimensionality of the former as that of the latter. -/
theorem finiteDimensional_extendScalars_obj {R : Type u} {S : Type} [CommRing R] [Field S]
    (f : R →+* S) {M : ModuleCat.{u} R}
    (h : FiniteDimensional S ((ModuleCat.extendScalars f).obj M)) :
    letI := f.toAlgebra; FiniteDimensional S (S ⊗[R] M) :=
  h

/-- Eigenvalues are invariant under conjugation by an isomorphism `c` of modules: if
`f = c.hom ≫ g ≫ c.inv` and `α` is an eigenvalue of `f`, it is an eigenvalue of `g`. -/
theorem hasEigenvalue_of_iso_conj {R : Type*} [CommRing R] {A B : ModuleCat R} (c : A ≅ B)
    {f : A ⟶ A} {g : B ⟶ B} (h : f = c.hom ≫ g ≫ c.inv) {α : R}
    (hα : Module.End.HasEigenvalue f.hom α) : Module.End.HasEigenvalue g.hom α := by
  refine hasEigenvalue_of_linearEquiv_comp_eq c.symm.toLinearEquiv ?_ hα
  have : g ≫ c.inv = c.inv ≫ f := by rw [h]; simp
  exact congrArg ModuleCat.Hom.hom this

end Algebra

section Points

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The `m`-th power of the geometric Frobenius of `Spec k̄` followed by the `(e · m)`-th iterate of
the absolute `p`-power Frobenius of `Spec k̄`, where `|k| = pᵉ`, is the identity. -/
theorem specGeometricFrobenius_pow_hom_comp_iterateFrobenius (m : ℕ)
    (hK : (ringChar k : Γ(Spec (.of (AlgebraicClosure k)), ⊤)) = 0) :
    (specGeometricFrobenius k ^ m).asIso.hom ≫
      (Spec (.of (AlgebraicClosure k))).iterateFrobenius (FiniteField.ringChar_prime k) hK
        (FiniteField.frobeniusExponent k * m) = 𝟙 _ := by
  induction m with
  | zero => rw [mul_zero, Scheme.iterateFrobenius_zero, pow_zero, Aut.one_hom, Category.comp_id]
  | succ m ih =>
    rw [Nat.mul_succ, Scheme.iterateFrobenius_add, pow_succ, Aut.mul_hom, Category.assoc,
      reassoc_of% ih, ← specGeometricFrobenius_inv_eq_iterateFrobenius k, Iso.hom_inv_id]

omit [Finite k] in
/-- The chosen geometric point `s_x` of the geometric fibre over a closed point `x` is a section of
the structure morphism of the geometric fibre to `Spec k̄`. The package states the same lemma as
`AlgebraicGeometry.Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricFiberToAlgebraicClosure`
in a module (`WeilConjectures.WeilSheaf.BoundaryStrictHenselization`) that this file does not
import; the proof is the same. -/
theorem geometricFiberPointOfFinitePoint_comp_toAlgebraicClosure (x : X.finitePoints) :
    f.geometricFiberPointOfFinitePoint x ≫ f.geometricFiberToAlgebraicClosure = 𝟙 _ :=
  letI := (f.residueFieldAlgebraMap x.1).toAlgebra
  have : Finite (X.residueField x.1) := X.mem_finitePoints.1 x.2
  have : Module.Finite k (X.residueField x.1) := Module.Finite.of_finite
  f.geometricFiberPoint_comp_geometricFiberToAlgebraicClosure (K := X.residueField x.1)
    IsAlgClosed.lift (X.fromSpecResidueField x.1) (f.specMap_residueFieldAlgebraMap x.1).symm

/-- The chosen geometric point `s_x` of the geometric fibre over a closed point `x` of degree `d` is
fixed by the `d`-th power `Φᵈ` of the Frobenius of the geometric fibre: `s_x ≫ Φᵈ = s_x`. Indeed
`Φᵈ` is the `d`-th power of the geometric Galois Frobenius followed by the `(e · d)`-th iterate of
the absolute Frobenius (`|k| = pᵉ`); the first moves `s_x` by the `d`-th power of the geometric
Frobenius of `Spec k̄`, and the absolute Frobenius commutes with `s_x`. -/
theorem geometricFiberPointOfFinitePoint_comp_frobenius_pow (x : X.finitePoints) :
    f.geometricFiberPointOfFinitePoint x ≫
        End.asHom (End.of f.geometricFiberFrobenius ^ f.degreeOver x.1) =
      f.geometricFiberPointOfFinitePoint x := by
  have hK : (ringChar k : Γ(Spec (.of (AlgebraicClosure k)), ⊤)) = 0 :=
    (Scheme.isOfCharacteristic_Spec ringChar_cast_algebraicClosure)
  have h₁ := f.iterateFrobenius_geometricFiber_mul_eq' (FiniteField.ringChar_prime k)
    f.isOfCharacteristic_geometricFiber (f.degreeOver x.1)
  have h₂ : End.asHom (End.of f.geometricFiberFrobenius ^ f.degreeOver x.1) =
      (f.geometricGaloisFrobenius ^ f.degreeOver x.1).asIso.hom ≫
        f.geometricFiber.iterateFrobenius (FiniteField.ringChar_prime k)
          f.isOfCharacteristic_geometricFiber
          (FiniteField.frobeniusExponent k * f.degreeOver x.1) := by
    rw [h₁, Iso.hom_inv_id_assoc]
  rw [h₂, ← Category.assoc, f.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow,
    Category.assoc, Scheme.comp_iterateFrobenius _ _ _ hK, ← Category.assoc,
    specGeometricFrobenius_pow_hom_comp_iterateFrobenius, Category.id_comp]

end Points

/-- **Transport of pointwise purity** (`PointwisePurityTransportStatement`). If data
`W : WeilSheafData X₀ D L` satisfy the stalk compatibility (S) at closed points and the lisse
reduction system `L` is pointwise pure of weight `w`, the Weil sheaf of `W` is punctually `ι`-pure
of weight `w` for every `ι : ℚ̄_ℓ →+* ℂ`. -/
theorem pointwisePurityTransport : PointwisePurityTransportStatement.{u, wX, wY, wR} := by
  intro k _ _ X₀ _ _ _ _ ℓ _ _ _ _ 𝒪 K _ _ _ _ P D L W hS w hpure ι x α hα
  -- `d`, the degree of `x`, is positive; the lift is `Φᵈ` and the fixed point is `s_x`.
  have hd0 : 0 < (X₀ ↘ Spec (.of k)).degreeOver x.1 :=
    Nat.pos_of_ne_zero ((X₀ ↘ Spec (.of k)).degreeOver_ne_zero x.2)
  let Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base :=
    Over.homMk (End.asHom (End.of (X₀ ↘ Spec (.of k)).geometricFiberFrobenius ^
        (X₀ ↘ Spec (.of k)).degreeOver x.1))
      (End.asHom_pow_comp_of_comp_eq
        (X₀ ↘ Spec (.of k)).geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure _)
  have hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^
          (X₀ ↘ Spec (.of k)).degreeOver x.1) :=
    End.asHom_pow_comp_eq_comp_asHom_pow
      (X₀ ↘ Spec (.of k)).geometricFiberFrobenius_comp_geometricFiberProj _
  have hFs : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberToAlgebraicClosure =
      (X₀ ↘ Spec (.of k)).geometricFiberToAlgebraicClosure :=
    Over.w Fj
  let y : fixedPoints (geometricFibre k X₀).base.hom (𝟙 _) (𝟙 _) Fj.left :=
    ⟨(X₀ ↘ Spec (.of k)).geometricFiberPointOfFinitePoint x, by
      rw [Category.id_comp]
      exact geometricFiberPointOfFinitePoint_comp_toAlgebraicClosure _ x,
      by
      rw [Category.comp_id]
      exact (geometricFiberPointOfFinitePoint_comp_frobenius_pow _ x).symm⟩
  -- (S) with `j = d`: `stalkOperator` is conjugate to the Frobenius of `F.stalk x`.
  obtain ⟨e, he⟩ := hS _ hd0 Fj hFj y x
    ((X₀ ↘ Spec (.of k)).geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base x)
  rw [Nat.div_self hd0, pow_one] at he
  have h₁ := hasEigenvalue_of_linearEquiv_comp_eq e he hα
  -- `stalkOperator` is the extension `M` of the local operator `lo`, conjugated by an isomorphism
  -- `c`; pass to `M`, then through `ULift` and `extendScalars` to `(K ⊗ lim lo) ⊗ ℚ̄_ℓ`.
  let lo := localOperator (S := (fibreSystem X₀ D.realization L).obj)
    (fibreFrobeniusCoefficient X₀ D.realization L _ Fj hFj).hom (𝟙 _) y.1 y.2.2
  let c := (proEtaleStalk ℓ y.1 0).mapIso W.iso.symm ≪≫
    ((D.stalkIso (geometricFibre k X₀) y.1).app (fibreSystem X₀ D.realization L)).symm ≪≫
    (extendedLambdaModules P).mapIso (stalkDiagramIso _ y.1).symm
  have h₂ := hasEigenvalue_of_iso_conj c (g := (extendedLambdaModules P).map lo) (by
    simp only [c, lo, Iso.trans_hom, Iso.trans_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv, Iso.app_hom,
      Iso.app_inv, Category.assoc]
    rfl) h₁
  have h₃ : Module.End.HasEigenvalue
      ((ModuleCat.extendScalars P.embedding).map ((lambdaModules K).map lo)).hom α :=
    hasEigenvalue_of_linearEquiv_comp_eq ULift.moduleEquiv.symm
      (g := ((extendedLambdaModules P).map lo).hom) (LinearMap.ext fun _ => rfl) h₂
  have h₄ := hasEigenvalue_extendScalars_map P.embedding _ h₃
  -- `K ⊗ lim_n (S_n)_{s_x}` is finite-dimensional, since `F.stalk x` is.
  have hfin₁ : FiniteDimensional (PadicAlgCl ℓ)
      ((proEtaleStalk ℓ y.1 0).obj (derivedCarrier W.weilSheaf W.constructible)) :=
    LinearEquiv.finiteDimensional e.symm
  have hfin₂ : FiniteDimensional (PadicAlgCl ℓ)
      (ULift.{u + 1} ((ModuleCat.extendScalars P.embedding).obj ((lambdaModules K).obj
        ((((fibreSystem X₀ D.realization L).obj ⋙ inverseImage (𝟙 _) 𝒪) ⋙
          inverseImage y.1 𝒪) ⋙ sections (Spec (.of (AlgebraicClosure k))) 𝒪)))) :=
    LinearEquiv.finiteDimensional c.toLinearEquiv
  have hfin₃ : FiniteDimensional (PadicAlgCl ℓ)
      ((ModuleCat.extendScalars P.embedding).obj ((lambdaModules K).obj
        ((((fibreSystem X₀ D.realization L).obj ⋙ inverseImage (𝟙 _) 𝒪) ⋙
          inverseImage y.1 𝒪) ⋙ sections (Spec (.of (AlgebraicClosure k))) 𝒪))) :=
    LinearEquiv.finiteDimensional ULift.moduleEquiv
  have hfin₄ := finiteDimensional_extendScalars_obj P.embedding hfin₃
  let := P.embedding.toAlgebra
  have hfin₅ : FiniteDimensional K ((lambdaModules K).obj
        ((((fibreSystem X₀ D.realization L).obj ⋙ inverseImage (𝟙 _) 𝒪) ⋙
          inverseImage y.1 𝒪) ⋙ sections (Spec (.of (AlgebraicClosure k))) 𝒪)) :=
    finiteDimensional_of_baseChange (L := PadicAlgCl ℓ)
  -- `ι α` is an eigenvalue of the extension to `ℂ`; pointwise purity applies.
  have h₅ := hasEigenvalue_baseChange_comp P.embedding ι _ h₄
  have hw := (hpure _ hd0 Fj.left hFj hFs y (ι.comp P.embedding) (ι α) h₅).hasComplexWeight
  rw [hw]
  rfl

end Langlands.Geometry.LambdaAdicWeilSheaf
