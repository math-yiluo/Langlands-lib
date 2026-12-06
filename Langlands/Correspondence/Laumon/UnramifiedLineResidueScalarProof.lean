import Langlands.Correspondence.Laumon.UnramifiedLineGeometricPointStatement
import Langlands.Correspondence.Laumon.ConstantLisseUnramifiedLine
import Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut
import Langlands.Correspondence.Laumon.NearbyStalkInertia
import Langlands.Correspondence.Laumon.FieldMonodromySectionScalar
import Langlands.AlgebraicGeometry.ProEtaleSectionPullbackScalar
import Langlands.AlgebraicGeometry.ProEtaleDerivedSectionPullback
import Langlands.Correspondence.Laumon.PointUnitEnd
import WeilConjectures.CategoryTheory.ModuleObjects.RegularEndBijective

/-!
# The residue automorphism acts on the trivialized unramified line by the character: lemmas

Lemmas for `UnramifiedLineResidueScalarStatement` (module
`Langlands.Correspondence.Laumon.UnramifiedLineGeometricPointStatement`), which the module
`Langlands.Correspondence.Laumon.UnramifiedLineResidueScalar` proves. Let `k` be a finite field,
`χ` an unramified `ℓ`-adic character of `Gal(K^sep/K)`, `K = k((t))`, `V` its unramified line on
`Spec k`, `σ = completionRestriction k σ'` and `τ = strictResidueGalois σ` the induced automorphism
of the strict residue field `k̄`. The statement says that the descent datum of the pullback of
`V` to `Spec k̄`, carried to the unit by a trivialization, is the multiplication by `χ(σ')` on the
degree-zero cohomology of the stalk complex. Laumon (1987), (2.1.2.1) and (2.5.2).

* `fieldMonodromy_unramifiedLine_constantsGalois`: the restriction of `σ` to the constants `C`
  acts on the stalk of `V` at `fieldGeometricPoint k C` by `χ(σ')`.
* Section `Residue`: the embedding `strictResidueClosureHom : k̄ → C̄` into the algebraic closure
  of the constants and the point `strictResidueClosurePoint : Spec C̄ ⟶ Spec k̄`, which lies over
  `fieldGeometricPoint k C` and intertwines `Spec τ` with `fieldGaloisSpecIso`.
* `upperStarSectionMap_strictResidueGalois`: pulling an isomorphism `w : 𝟙 ⟶ a^* M` back along
  `Spec τ` multiplies it by `χ(σ')`, where `M` is the condensed model of `V` and
  `a : Spec k̄ ⟶ Spec k`. It is obtained from the field monodromy on `Spec C̄`
  (`upperStarSectionMap_fieldGaloisSpecIso_eq`) by descent along `strictResidueClosurePoint`
  (`Langlands.AlgebraicGeometry.εIso_hom_comp_map_comp_εIso_inv_eq` and
  `eq_scalarEndRingHom_of_εIso_conj`).
* Section `Derived`: a trivialization `T` of the derived pullback of `M[0]` is induced in degree
  zero by an isomorphism `w` (`exists_isIso_singleFunctor_map_eq`), and then
  `pullbackTransportScalar` is the degree-zero image of the scalar by which pulling back
  multiplies `w` (`pullbackTransportScalar_eq_singleFunctor_map`).
* Section `Point`: on a point `Spec F`, a constant scalar placed in degree zero acts on the
  degree-zero cohomology of the stalk complex by that scalar
  (`homologyFunctor_zero_map_pointComplexMap_eq_smul`), and the combination
  `homologyFunctor_zero_map_pointComplexMap_pullbackTransportScalar` of the above.
* `scalarEndRingHom_asHom_eq_regularEndRingHom`: the action of a constant `c ∈ ℚ̄_ℓ` on the unit
  is the multiplication by the constant global section `c` of the regular module.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal

namespace Langlands.Henniart.Laumon

attribute [local instance] endConstantsAlgebra isSepClosure_endConstants
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Constants

variable (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The restriction to the constants of `σ = completionRestriction k σ'` acts on the stalk of the
unramified line of `χ` at `fieldGeometricPoint k C` by the scalar `χ(σ')`. -/
theorem fieldMonodromy_unramifiedLine_constantsGalois
    (χ : LocalNumerical.ladicUnramifiedCharacters (LaurentSeries k)
      (SeparableClosure (LaurentSeries k)) ℓ)
    (σ' : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k))
    (v : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint k (endConstants k))
      (unramifiedLine k ℓ χ)) :
    fieldMonodromy ℓ k (endConstants k) (unramifiedLine k ℓ χ)
        (constantsGalois k (completionRestriction k σ')) v = (χ.1 σ' : PadicAlgCl ℓ) • v := by
  let b := unramifiedLineConstantsEquiv k ℓ χ
  have h1 := LinearMap.congr_fun (b.isIntertwining' (completionRestriction k σ')) v
  exact b.toLinearEquiv.injective (h1.trans
    (((unramifiedLineMonodromy k ℓ χ).2.1 .zero σ' _).trans (b.toLinearEquiv.map_smul _ _).symm))

end Constants

section Residue

variable (k : Type u) [Field k] [Finite k]

/-- The embedding `k̄ → C̄` of the strict residue field into the algebraic closure of the
constants `C`, inverse to the reduction of the constants followed by `C → C̄`. -/
def strictResidueClosureHom : strictResidueRing k →+* AlgebraicClosure (endConstants k) :=
  (algebraMap (endConstants k) (AlgebraicClosure (endConstants k))).comp
    (strictConstantsResidueEquiv k).symm.toRingHom

omit [Finite k] in
/-- `k → k̄ → C̄` is the algebra map `k → C̄`. -/
theorem strictResidueClosureHom_comp_baseHom :
    (strictResidueClosureHom k).comp (strictResidueBaseHom k) =
      algebraMap k (AlgebraicClosure (endConstants k)) := by
  refine RingHom.ext fun a => ?_
  change algebraMap (endConstants k) (AlgebraicClosure (endConstants k))
      ((strictConstantsResidueEquiv k).symm
        (strictConstantsResidueEquiv k (endConstantsHom k a))) = _
  rw [RingEquiv.symm_apply_apply, IsScalarTower.algebraMap_apply k (endConstants k)
    (AlgebraicClosure (endConstants k))]
  rfl

omit [Finite k] in
/-- On the reduction of a constant `c ∈ C`, `strictResidueClosureHom` is the algebra map
`C → C̄`. -/
theorem strictResidueClosureHom_strictConstantsResidueEquiv (c : endConstants k) :
    strictResidueClosureHom k (strictConstantsResidueEquiv k c) =
      algebraMap (endConstants k) (AlgebraicClosure (endConstants k)) c :=
  congrArg (algebraMap (endConstants k) (AlgebraicClosure (endConstants k)))
    ((strictConstantsResidueEquiv k).symm_apply_apply c)

/-- On reductions of constants, `strictResidueClosureHom` intertwines the residue automorphism
`strictResidueGalois σ` with the lift `fieldGaloisLift` of the restriction of `σ` to the
constants. -/
theorem strictResidueClosureHom_strictResidueGalois_strictConstantsResidueEquiv
    (σ : Gal(endGenericClosure k/endField k)) (c : endConstants k) :
    strictResidueClosureHom k (strictResidueGalois σ (strictConstantsResidueEquiv k c)) =
      fieldGaloisLift k (endConstants k) (constantsGalois k σ)
        (strictResidueClosureHom k (strictConstantsResidueEquiv k c)) := by
  have e : strictResidueGalois σ (strictConstantsResidueEquiv k c) =
      strictConstantsResidueEquiv k (constantsGalois k σ c) := by
    rw [strictConstantsResidueEquiv_apply, strictConstantsResidueEquiv_apply,
      strictConstantsResidue_constantsGalois]
  exact (congrArg (strictResidueClosureHom k) e).trans
    ((strictResidueClosureHom_strictConstantsResidueEquiv k _).trans
      ((fieldGaloisLift_algebraMap k (endConstants k) (constantsGalois k σ) c).symm.trans
        (congrArg (fieldGaloisLift k (endConstants k) (constantsGalois k σ))
          (strictResidueClosureHom_strictConstantsResidueEquiv k c).symm)))

/-- `strictResidueClosureHom` intertwines the residue automorphism `strictResidueGalois σ` with
the lift `fieldGaloisLift` to `C̄` of the restriction of `σ` to the constants. -/
theorem strictResidueClosureHom_strictResidueGalois (σ : Gal(endGenericClosure k/endField k))
    (x : strictResidueRing k) :
    strictResidueClosureHom k (strictResidueGalois σ x) =
      fieldGaloisLift k (endConstants k) (constantsGalois k σ) (strictResidueClosureHom k x) := by
  have h := strictResidueClosureHom_strictResidueGalois_strictConstantsResidueEquiv k σ
    ((strictConstantsResidueEquiv k).symm x)
  have hx : strictConstantsResidueEquiv k ((strictConstantsResidueEquiv k).symm x) = x :=
    (strictConstantsResidueEquiv k).apply_symm_apply x
  exact (congrArg (fun y => strictResidueClosureHom k (strictResidueGalois σ y)) hx).symm.trans
    (h.trans (congrArg (fun y => fieldGaloisLift k (endConstants k) (constantsGalois k σ)
      (strictResidueClosureHom k y)) hx))

omit [Finite k] in
/-- If `t ≫ f = f ≫ g` in commutative rings, then `Spec g ≫ Spec f = Spec f ≫ Spec t`. -/
theorem spec_map_comp_spec_map_eq {A B : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ B) (t : A ⟶ A)
    (h : t ≫ f = f ≫ g) : Spec.map g ≫ Spec.map f = Spec.map f ≫ Spec.map t := by
  rw [← Spec.map_comp, ← Spec.map_comp, h]

/-- The point `Spec C̄ ⟶ Spec k̄` of the strict residue field. -/
abbrev strictResidueClosurePoint :
    Spec (.of (AlgebraicClosure (endConstants k))) ⟶ Spec (.of (strictResidueRing k)) :=
  Spec.map (CommRingCat.ofHom (strictResidueClosureHom k))

omit [Finite k] in
/-- `strictResidueClosurePoint` lies over the geometric point `fieldGeometricPoint k C`. -/
theorem strictResidueClosurePoint_comp_baseHom :
    strictResidueClosurePoint k ≫ Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) =
      fieldGeometricPoint k (endConstants k) := by
  rw [fieldGeometricPoint_eq_specAlgebraMap, Scheme.specAlgebraMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, strictResidueClosureHom_comp_baseHom]

/-- `strictResidueClosurePoint` intertwines `fieldGaloisSpecIso` of the restriction of `σ` to the
constants with `Spec` of the residue automorphism `strictResidueGalois σ`. -/
theorem fieldGaloisSpecIso_hom_comp_strictResidueClosurePoint
    (σ : Gal(endGenericClosure k/endField k)) :
    (fieldGaloisSpecIso (constantsGalois k σ)).hom ≫ strictResidueClosurePoint k =
      strictResidueClosurePoint k ≫
        Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) σ)) := by
  have h : (fieldGaloisSpecIso (constantsGalois k σ)).hom =
      Spec.map (CommRingCat.ofHom (fieldGaloisLift k (endConstants k) (constantsGalois k σ) :
        AlgebraicClosure (endConstants k) →+* AlgebraicClosure (endConstants k))) := rfl
  rw [h]
  refine spec_map_comp_spec_map_eq _ _ _ (CommRingCat.hom_ext (RingHom.ext fun x => ?_))
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  exact strictResidueClosureHom_strictResidueGalois k σ x

end Residue

section ResidueSection

variable (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The scalar `χ(σ')` is an endomorphism of the unit on `Spec k̄` of the form `scalarEndRingHom`:
the scalar endomorphisms of the unit on the spectrum of the separably closed field `k̄` are
all its endomorphisms. -/
theorem surjective_scalarEndRingHom_strictResidueRing :
    Function.Surjective (scalarEndRingHom ℓ (Spec (.of (strictResidueRing k)))) := by
  let := (isField_strictResidueRing (k := k)).toField
  have := isSepClosed_strictResidueRing (k := k)
  exact (Langlands.AlgebraicGeometry.bijective_scalarEndRingHom ℓ (strictResidueRing k)).2

/-- **The residue automorphism acts on sections by the character.** For every isomorphism
`w : 𝟙 ⟶ a^* M` from the unit to the pullback along `a : Spec k̄ ⟶ Spec k` of the condensed model
`M` of the unramified line of `χ`, pulling `w` back along `Spec τ`, `τ` the residue automorphism of
`completionRestriction k σ'`, multiplies it by `χ(σ')`. -/
theorem upperStarSectionMap_strictResidueGalois
    (χ : LocalNumerical.ladicUnramifiedCharacters (LaurentSeries k)
      (SeparableClosure (LaurentSeries k)) ℓ)
    (σ' : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k))
    (w : 𝟙ₘ ⟶ (Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)))^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj
      ((adicSheafEquivCondensedMod ℓ (Spec (.of k))).functor.obj (unramifiedLine k ℓ χ).obj))
    [IsIso w] :
    upperStarSectionMap (Profinite.padicAlgClRingObj ℓ)
        (Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) (completionRestriction k σ'))))
        (strictResidueGalois_spec_comp_baseHom (completionRestriction k σ')) _ w =
      (scalarEndRingHom ℓ (Spec (.of (strictResidueRing k))) (χ.1 σ' : PadicAlgCl ℓ)).asHom ≫ w := by
  have hZ : Function.Injective
      (scalarEndRingHom ℓ (Spec (.of (AlgebraicClosure (endConstants k))))) :=
    (Langlands.AlgebraicGeometry.bijective_scalarEndRingHom ℓ
      (AlgebraicClosure (endConstants k))).1
  have hs := upperStarSectionMap_fieldGaloisSpecIso_eq (unramifiedLine k ℓ χ)
    (constantsGalois k (completionRestriction k σ')) (χ.1 σ' : PadicAlgCl ℓ)
    (fieldMonodromy_unramifiedLine_constantsGalois k ℓ χ σ')
    (upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) (strictResidueClosurePoint k)
      (strictResidueClosurePoint_comp_baseHom k) _ w)
  have hd := Langlands.AlgebraicGeometry.εIso_hom_comp_map_comp_εIso_inv_eq
    (Profinite.padicAlgClRingObj ℓ)
    (strictResidueGalois_spec_comp_baseHom (completionRestriction k σ'))
    (strictResidueClosurePoint_comp_baseHom k)
    (fieldGaloisSpecIso_over (constantsGalois k (completionRestriction k σ')))
    (fieldGaloisSpecIso_hom_comp_strictResidueClosurePoint k (completionRestriction k σ'))
    _ w _ hs
  have he := Langlands.AlgebraicGeometry.eq_scalarEndRingHom_of_εIso_conj ℓ
    (strictResidueClosurePoint k) _ (surjective_scalarEndRingHom_strictResidueRing k ℓ) hZ _ hd
  have e : (upperStarSectionMap (Profinite.padicAlgClRingObj ℓ)
        (Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) (completionRestriction k σ'))))
        (strictResidueGalois_spec_comp_baseHom (completionRestriction k σ')) _ w ≫ inv w) ≫ w =
      upperStarSectionMap (Profinite.padicAlgClRingObj ℓ)
        (Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) (completionRestriction k σ'))))
        (strictResidueGalois_spec_comp_baseHom (completionRestriction k σ')) _ w :=
    (Category.assoc _ (inv w) w).trans ((congrArg (fun x => _ ≫ x) (IsIso.inv_hom_id w)).trans
      (Category.comp_id _))
  exact e.symm.trans (congrArg (fun x => x ≫ w) he)

end ResidueSection

section Derived

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

open Langlands.CategoryTheory

omit [MonObj Λ] [IsCommMonObj Λ] in
/-- Cancellation of a morphism with a right inverse. -/
theorem eq_of_comp_eq_comp_of_comp_eq_id {C : Type*} [Category C] {X Y Z : C} (f g : X ⟶ Y)
    (k : Y ⟶ Z) (k' : Z ⟶ Y) (hk : k ≫ k' = 𝟙 Y) (h : f ≫ k = g ≫ k) : f = g :=
  calc f = (f ≫ k) ≫ k' := by rw [Category.assoc, hk, Category.comp_id]
    _ = (g ≫ k) ≫ k' := by rw [h]
    _ = g := by rw [Category.assoc, hk, Category.comp_id]

/-- A trivialization `e : Lp^*(M[0]) ≅ 𝟙` of the derived pullback of a degree-zero complex is
induced in degree zero: `e⁻¹`, followed by `Lp^*(M[0]) ≅ (p^* M)[0]`, is induced by an isomorphism
`w : 𝟙 ⟶ p^* M`. -/
theorem exists_isIso_singleFunctor_map_eq {S T : Scheme.{u}} (p : S ⟶ T)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ T))
    (e : L((p)^*⟦Λ⟧).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      𝟙_ (DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1})
        (condensedRingObj Λ S)))) :
    ∃ w : 𝟙ₘ ⟶ (p)^*⟦Λ⟧.obj M, IsIso w ∧
      e.inv ≫ leftDerivedSingleHom (p)^*⟦Λ⟧ (𝟙 _) = (DerivedCategory.singleFunctor _ 0).map w := by
  let D := @asIso _ _ _ _ (leftDerivedSingleHom (p)^*⟦Λ⟧ (𝟙 ((p)^*⟦Λ⟧.obj M)))
    (isIso_leftDerivedSingleHom (p)^*⟦Λ⟧ (𝟙 ((p)^*⟦Λ⟧.obj M)))
  let E : (DerivedCategory.singleFunctor _ 0).obj 𝟙ₘ ≅
      (DerivedCategory.singleFunctor _ 0).obj ((p)^*⟦Λ⟧.obj M) := e.symm ≪≫ D
  exact ⟨((DerivedCategory.singleFunctor _ 0).preimageIso E).hom, inferInstance,
    ((DerivedCategory.singleFunctor _ 0).map_preimage E.hom).symm⟩

/-- **The transported descent datum of a degree-zero complex.** Let `m ≫ a = a`, let `T` be a
trivialization of the derived pullback of `M[0]` along `a`, induced in degree zero by
`w : 𝟙 ≅ a^* M`, and suppose that pulling `w` back along `m` multiplies it by an endomorphism
`s` of the unit. Then `pullbackTransportScalar Λ h T` is `s` placed in degree zero. -/
theorem pullbackTransportScalar_eq_singleFunctor_map {A B : Scheme.{u}} {a : A ⟶ B} {m : A ⟶ A}
    (h : m ≫ a = a)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology B) Ab.{u + 1}) (condensedRingObj Λ B))
    (T : L((a)^*⟦Λ⟧).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅ 𝟙_ _)
    (w : 𝟙ₘ ⟶ (a)^*⟦Λ⟧.obj M)
    (hu : T.inv ≫ leftDerivedSingleHom (a)^*⟦Λ⟧ (𝟙 _) = (DerivedCategory.singleFunctor _ 0).map w)
    (s : (𝟙ₘ : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology A) Ab.{u + 1})
      (condensedRingObj Λ A)) ⟶ 𝟙ₘ)
    (hs : upperStarSectionMap Λ m h M w = s ≫ w) :
    pullbackTransportScalar Λ h T = (DerivedCategory.singleFunctor _ 0).map s := by
  have hY := Langlands.AlgebraicGeometry.leftDerivedUpperStarCompOfEq_inv_app_single Λ m h M w
    T.inv hu
  have h₁ : pullbackTransportScalar Λ h T ≫ T.inv ≫ leftDerivedSingleHom (a)^*⟦Λ⟧ (𝟙 _) =
      (Functor.Monoidal.εIso L((m)^*⟦Λ⟧)).hom ≫ L((m)^*⟦Λ⟧).map T.inv ≫
        (leftDerivedUpperStarCompOfEq Λ h).inv.app _ ≫ leftDerivedSingleHom (a)^*⟦Λ⟧ (𝟙 _) := by
    simp only [pullbackTransportScalar, Category.assoc]
    exact congrArg (fun x => _ ≫ _ ≫ _ ≫ x) (T.hom_inv_id_assoc _)
  have h₂ : (DerivedCategory.singleFunctor _ 0).map (upperStarSectionMap Λ m h M w) =
      (DerivedCategory.singleFunctor _ 0).map s ≫ T.inv ≫
        leftDerivedSingleHom (a)^*⟦Λ⟧ (𝟙 _) :=
    (congrArg (DerivedCategory.singleFunctor _ 0).map hs).trans
      (((DerivedCategory.singleFunctor _ 0).map_comp s w).trans
        (congrArg (fun x => (DerivedCategory.singleFunctor _ 0).map s ≫ x) hu.symm))
  let D := @asIso _ _ _ _ (leftDerivedSingleHom (a)^*⟦Λ⟧ (𝟙 ((a)^*⟦Λ⟧.obj M)))
    (isIso_leftDerivedSingleHom (a)^*⟦Λ⟧ (𝟙 ((a)^*⟦Λ⟧.obj M)))
  let E : (DerivedCategory.singleFunctor _ 0).obj 𝟙ₘ ≅
      (DerivedCategory.singleFunctor _ 0).obj ((a)^*⟦Λ⟧.obj M) := T.symm ≪≫ D
  exact eq_of_comp_eq_comp_of_comp_eq_id _ _ E.hom E.inv E.hom_inv_id (h₁.trans (hY.trans h₂))

end Derived

section Point

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

omit [MonObj Λ] [IsCommMonObj Λ] in
/-- If an endomorphism `g` of `P` commutes with all endomorphisms of `P`, and `p` is the
conjugate of `g` by an isomorphism `J : X ≅ P`, then `f ≫ g = p ≫ f` for every `f : X ⟶ P`. -/
theorem comp_eq_comp_of_iso_conj {C : Type*} [Category C] {X P : C} (J : X ≅ P) (p : X ⟶ X)
    (g : P ⟶ P) (hJ : J.inv ≫ p = g ≫ J.inv) (hg : ∀ t : P ⟶ P, t ≫ g = g ≫ t) (f : X ⟶ P) :
    f ≫ g = p ≫ f := by
  have hp : p = J.hom ≫ g ≫ J.inv := by rw [← hJ, Iso.hom_inv_id_assoc]
  calc f ≫ g = J.hom ≫ (J.inv ≫ f) ≫ g := by simp
    _ = J.hom ≫ g ≫ J.inv ≫ f := by rw [hg]
    _ = p ≫ f := by rw [hp, Category.assoc, Category.assoc]

/-- The multiplications by global sections of the condensed ring are central among the
endomorphisms of the regular module. -/
theorem comp_regularEndRingHom_eq {X : Scheme.{u}} (a : MonObj.Γ (condensedRingObj Λ X))
    (t : Mod.regular (condensedRingObj Λ X) ⟶ Mod.regular (condensedRingObj Λ X)) :
    t ≫ (Mod.regularEndRingHom a).asHom = (Mod.regularEndRingHom a).asHom ≫ t := by
  obtain ⟨s', hs'⟩ := Mod.regularEndRingHom_surjective (End.of t)
  have ht : t = (Mod.regularEndRingHom s').asHom := by rw [hs']
  rw [ht, ← End.mul_asHom, ← End.mul_asHom, ← map_mul, ← map_mul, mul_comm]

variable {F : Type u} [CommRing F]

/-- **Scalars on the point act on degree-zero stalk cohomology by the scalars.** On a point
`Spec F`, the multiplication by a constant scalar `a ∈ Γ Λ` on the regular module placed in degree
zero induces the multiplication by `a` on the degree-zero cohomology of
`RΓ(Spec ℤ, Rπ_*(Λ_P[0]))`. -/
theorem homologyFunctor_zero_map_singleFunctor_regularEndRingHom (a : MonObj.Γ Λ)
    (y : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) 0).obj
        ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj ((DerivedCategory.singleFunctor _ 0).obj
            (Mod.regular (condensedRingObj Λ (Spec (.of F)))))))) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) 0).map
        ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).map ((DerivedCategory.singleFunctor _ 0).map
            (Mod.regularEndRingHom (condensedRingScalarSections Λ (Spec (.of F)) a)).asHom)))).hom
        y = a • y := by
  let P₀ := (DerivedCategory.singleFunctor _ 0).obj
    (Mod.regular (condensedRingObj Λ (Spec (.of F))))
  let G : P₀ ⟶ P₀ := (DerivedCategory.singleFunctor _ 0).map
    (Mod.regularEndRingHom (condensedRingScalarSections Λ (Spec (.of F)) a)).asHom
  let z := shiftFunctorZero' (DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
    (condensedRingObj Λ (Spec (.of F))))) (-0 : ℤ) neg_zero
  let J := pointUnitShiftIso (F := F) Λ 0 ≪≫ z.app P₀
  have hJ : J.inv ≫ pointUnitScalar 0 a = G ≫ J.inv := by
    have h₁ := pointUnitShiftIso_inv_comp_map (F := F) Λ 0 a
    have h₂ := z.inv.naturality G
    simp only [J, Iso.trans_inv, Iso.app_inv, Category.assoc, Functor.id_map] at h₂ ⊢
    rw [h₁, ← Category.assoc, ← h₂, Category.assoc]
  have hg : ∀ t : P₀ ⟶ P₀, t ≫ G = G ≫ t := by
    intro t
    obtain ⟨t', rfl⟩ := (DerivedCategory.singleFunctor _ 0).map_surjective t
    rw [← Functor.map_comp, ← Functor.map_comp, comp_regularEndRingHom_eq]
  apply (pointSectionsHomEquiv Λ 0 P₀).injective
  refine (pointSectionsHomEquiv_map Λ 0 _ y).trans ?_
  refine ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv_naturality_right_symm
    _ _).trans ?_
  refine (congrArg (· ≫ G) (Equiv.symm_apply_apply _ _)).trans ?_
  refine Eq.trans ?_ (pointSectionsHomEquiv_smul Λ 0 P₀ a y).symm
  exact comp_eq_comp_of_iso_conj J _ G hJ hg _

/-- **Scalars on the point act on degree-zero stalk cohomology by the scalars**, for an
endomorphism `P` of the unit given as the multiplication by a constant scalar `a ∈ Γ Λ` placed in
degree zero: `P` induces the multiplication by `a` on the degree-zero cohomology of the stalk
complex `RΓ(Spec ℤ, Rπ_* 𝟙)`. -/
theorem homologyFunctor_zero_map_pointComplexMap_eq_smul (a : MonObj.Γ Λ)
    (P : 𝟙_ (DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of F))))) ⟶ 𝟙_ _)
    (s : (𝟙ₘ : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of F)))) ⟶ 𝟙ₘ)
    (hP : P = (DerivedCategory.singleFunctor _ 0).map s)
    (hs : s = (Mod.regularEndRingHom (condensedRingScalarSections Λ (Spec (.of F)) a)).asHom) :
    ∀ y, ((DerivedCategory.homologyFunctor _ 0).map (pointComplexMap Λ P)).hom y = a • y := by
  subst hP hs
  exact fun y => homologyFunctor_zero_map_singleFunctor_regularEndRingHom Λ a y

/-- **The transported descent datum on a point acts on stalk cohomology by a scalar.** Let
`p : Spec F ⟶ B` and `m` with `m ≫ p = p`, let `V = M[0]` be a degree-zero complex on `B` and
`T : Lp^* V ≅ 𝟙` a trivialization. Suppose that pulling back along `m` multiplies every
isomorphism `w : 𝟙 ⟶ p^* M` by the multiplication `s` by a constant scalar `a ∈ Γ Λ`. Then
`pullbackTransportScalar Λ h T` induces the multiplication by `a` on the degree-zero cohomology of
the stalk complex.

The ring `Γ Λ` of `a` is written with the monoidal structure
`GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall` on condensed abelian groups, the
one in the type of `Profinite.PadicAlgCl.constRingHom`. It unfolds to `Sheaf.monoidalCategory`,
which the other statements of this file use, so the two typings of `Γ Λ` are definitionally
equal; the conclusion then has syntactically the form of `UnramifiedLineResidueScalarStatement`.
The complex `V` is a variable with `hV : V = M[0]`, so that it can be instantiated by
`unramifiedLineComplex`. -/
theorem homologyFunctor_zero_map_pointComplexMap_pullbackTransportScalar
    (a : @MonObj.Γ _ _ (GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall Ab.{u + 1}
      (coherentTopology Profinite.{u})) Λ _)
    {B : Scheme.{u}} {p : Spec (.of F) ⟶ B} {m : Spec (.of F) ⟶ Spec (.of F)} (h : m ≫ p = p)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology B) Ab.{u + 1}) (condensedRingObj Λ B))
    {V : DerivedCategory
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology B) Ab.{u + 1}) (condensedRingObj Λ B))}
    (T : L((p)^*⟦Λ⟧).obj V ≅ 𝟙_ _)
    (hV : V = (DerivedCategory.singleFunctor _ 0).obj M)
    (s : (𝟙ₘ : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of F)))) ⟶ 𝟙ₘ)
    (hw : ∀ w : 𝟙ₘ ⟶ (p)^*⟦Λ⟧.obj M, IsIso w → upperStarSectionMap Λ m h M w = s ≫ w)
    (hs : s = (Mod.regularEndRingHom (condensedRingScalarSections Λ (Spec (.of F)) a)).asHom) :
    ∀ y, ((DerivedCategory.homologyFunctor _ 0).map
      (pointComplexMap Λ (pullbackTransportScalar Λ h T))).hom y = a • y := by
  subst hV
  have hB := exists_isIso_singleFunctor_map_eq Λ p M T
  exact homologyFunctor_zero_map_pointComplexMap_eq_smul Λ a _ s
    (pullbackTransportScalar_eq_singleFunctor_map Λ h M T hB.choose hB.choose_spec.2 s
      (hw _ hB.choose_spec.1)) hs

end Point

section Scalar

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The action `scalarEndRingHom` of a constant `c ∈ ℚ̄_ℓ` on the unit of module objects over
`Y` is the multiplication by the constant global section `c` of the regular module. -/
theorem scalarEndRingHom_asHom_eq_regularEndRingHom (Y : Scheme.{u}) (c : PadicAlgCl ℓ) :
    (scalarEndRingHom ℓ Y c).asHom = (Mod.regularEndRingHom
      (condensedRingScalarSections (Profinite.padicAlgClRingObj ℓ) Y
        (Profinite.PadicAlgCl.constRingHom ℓ c))).asHom := by
  let adj := pointUpperStarLowerStarAdjunction.comp
    (upperStarLowerStarAdjunction Ab.{u + 1} (toSpecZ Y))
  have : PreservesColimitsOfSize.{0, 0} (upperStarFromPoint Y) :=
    adj.leftAdjoint_preservesColimits
  have : PreservesBinaryBiproducts (upperStarFromPoint Y) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (upperStarFromPoint Y).Additive := Functor.additive_of_preservesBinaryBiproducts _
  exact (congrArg End.asHom (scalarEndRingHom_eq_map ℓ Y c)).trans
    ((upperStarFromPoint Y).mapMod_map_regularEndRingHom (Profinite.padicAlgClRingObj ℓ)
      (Profinite.PadicAlgCl.constRingHom ℓ c))

end Scalar

end Langlands.Henniart.Laumon
