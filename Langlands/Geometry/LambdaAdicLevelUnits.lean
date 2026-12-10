import Langlands.Geometry.LambdaAdicComparisonInputs
import WeilConjectures.Mathlib.CategoryTheory.Sites.Whiskering
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReduction
import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsShortExact
import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsUnit

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open EtaleDerivedSections EtaleFrobeniusCorrespondenceLefschetz MonoidalCategory
open scoped CategoryTheory.Obj

section Torsion

variable {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] {X : Scheme.{u}}

omit [IsLocalRing 𝒪] in
/-- The fibre functor of a point of the small étale site is additive, being a left adjoint. -/
private theorem sheafFiber_additive (Φ : GrothendieckTopology.Point.{u} X.smallEtaleTopology) :
    (Φ.sheafFiber (A := ModuleCat.{u} 𝒪)).Additive :=
  haveI : HasBinaryBiproducts (ModuleSheaf X 𝒪) := inferInstance
  haveI := Functor.preservesZeroMorphisms_of_isLeftAdjoint (Φ.sheafFiber (A := ModuleCat.{u} 𝒪))
  haveI : PreservesColimitsOfSize.{0, 0} (Φ.sheafFiber (A := ModuleCat.{u} 𝒪)) :=
    (Φ.skyscraperSheafAdjunction (A := ModuleCat.{u} 𝒪)).leftAdjoint_preservesColimits
  haveI := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (Φ.sheafFiber (A := ModuleCat.{u} 𝒪))
  Functor.additive_of_preservesBinaryBiproducts _

/-- At a geometric point, `ℓ ^ (n + 1)` kills the fibre of the `n`-th level of a lisse
reduction system when `ℓ` lies in the maximal ideal: the fibre is a quotient of the next
fibre by `𝔪 ^ (n + 1)`. -/
private theorem lisseLevel_fiber_torsion {L : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪}
    (hL : IsLisseReductionSystem L) {ℓ : ℕ} (hℓ : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪)
    (n : ℕ) (Ω' : Type u) [Field Ω'] [IsSepClosed Ω'] (x : Spec (.of Ω') ⟶ X) :
    (Scheme.pointSmallEtale x).sheafFiber.map (((ℓ : ℤ) ^ (n + 1)) • 𝟙 (L.obj (op n))) = 0 := by
  have := sheafFiber_additive (𝒪 := 𝒪) (Scheme.pointSmallEtale x)
  rw [Functor.map_zsmul, CategoryTheory.Functor.map_id]
  obtain ⟨hsurj, hker⟩ := hL.2 Ω' x n
  ext y
  obtain ⟨z, rfl⟩ := hsurj y
  have hz : ((ℓ : 𝒪) ^ (n + 1)) • z ∈
      (IsLocalRing.maximalIdeal 𝒪 ^ (n + 1)) • (⊤ : Submodule 𝒪 _) :=
    Submodule.smul_mem_smul (Ideal.pow_mem_pow hℓ (n + 1)) Submodule.mem_top
  rw [← hker, LinearMap.mem_ker, map_smul] at hz
  simp only [ModuleCat.hom_zsmul, ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.zero_apply]
  rw [← Int.cast_smul_eq_zsmul 𝒪]
  push_cast
  exact hz

/-- If `ℓ` lies in the maximal ideal, then `ℓ ^ (n + 1)` kills the `n`-th level of a lisse
reduction system. -/
theorem lisseLevel_torsion {L : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪} (hL : IsLisseReductionSystem L)
    {ℓ : ℕ} (hℓ : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪) (n : ℕ) :
    ((ℓ : ℤ) ^ (n + 1)) • 𝟙 (L.obj (op n)) = 0 := by
  apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyFaithful
    (ModuleCat.{u} 𝒪)).map_injective
  rintro ⟨Φ, hΦ⟩
  obtain ⟨s⟩ := hΦ
  rw [Functor.map_zero]
  exact lisseLevel_fiber_torsion hL hℓ n _ _

end Torsion

section Additivity

section ConstRing

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) (T : Type (u + 1)) [CommRing T]

/-- Module objects over the constant ring sheaf are sheaves of modules additively. -/
instance modToSheafModule_additive : (Sheaf.modToSheafModule J T).Additive := by
  have : (Sheaf.modToSheafModule J T ⋙
      sheafCompose J (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})).Additive :=
    ⟨fun {_ _ _ _} => rfl⟩
  exact Functor.additive_of_comp_faithful _
    (sheafCompose J (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1}))

/-- The identification of sheaves of modules with module objects over the constant ring sheaf
is additive. -/
instance modConstRingSheafEquivalence_inverse_additive :
    (Sheaf.modConstRingSheafEquivalence J T).inverse.Additive :=
  haveI : (Sheaf.modConstRingSheafEquivalence J T).functor.Additive :=
    modToSheafModule_additive J T
  inferInstance

end ConstRing

end Additivity

section Level

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K) (X : Scheme.{u})

/-- Pulling étale sheaves of modules back to discrete pro-étale modules is additive. -/
instance discreteLevel_additive : (discreteLevel P X).Additive := by
  unfold discreteLevel
  dsimp only
  infer_instance

/-- The pulled-back levels of a lisse reduction system are killed by `ℓ ^ (n + 1)`. -/
theorem discreteLevel_torsion [IsLocalRing 𝒪] {L : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪}
    (hL : IsLisseReductionSystem L) (hℓ : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪) (n : ℕ) :
    ((ℓ : ℤ) ^ (n + 1)) • 𝟙 ((discreteLevel P X).obj (L.obj (op n))) = 0 := by
  rw [← (discreteLevel P X).map_id, ← Functor.map_zsmul, lisseLevel_torsion hL hℓ n,
    Functor.map_zero]

end Level


section Reduction

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] (m : ℕ)

/-- The reduction `𝒪_E → 𝒪_E ⧸ ℓ ^ m` as a morphism of abelian groups. -/
noncomputable def reductionAb :
    AddCommGrpCat.of (ULift.{u + 1} (PadicAlgCl.integers ℓ E)) ⟶
      AddCommGrpCat.of (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E m)) :=
  AddCommGrpCat.ofHom
    { toFun x := ULift.up (PadicAlgCl.integersModPowMk ℓ E m x.down)
      map_zero' := ULift.ext (map_zero _)
      map_add' a b := ULift.ext (map_add _ a.down b.down) }

/-- `ℓ ^ m` vanishes in `𝒪_E ⧸ ℓ ^ m`. -/
lemma zsmul_id_comp_reductionAb :
    ((ℓ : ℤ) ^ m • 𝟙 (AddCommGrpCat.of (ULift.{u + 1} (PadicAlgCl.integers ℓ E)))) ≫
      reductionAb.{u} ℓ E m = 0 := by
  ext x
  simp [reductionAb, zsmul_eq_mul, PadicAlgCl.natCast_pow_eq_zero_integersModPow]

/-- `0 → 𝒪_E --ℓ ^ m--> 𝒪_E → 𝒪_E ⧸ ℓ ^ m → 0` is short exact. -/
lemma shortExact_reductionAb :
    (ShortComplex.mk _ _ (zsmul_id_comp_reductionAb.{u} ℓ E m)).ShortExact := by
  have hl : ((ℓ : PadicAlgCl.integers ℓ E) ^ m) ≠ 0 := by
    refine pow_ne_zero m fun h ↦ PadicAlgCl.natCast_ne_zero_of_algebra (l := ℓ) (E := E) ?_
    simpa using congrArg Subtype.val h
  have hf (a : ULift.{u + 1} (PadicAlgCl.integers ℓ E)) :
      (((ℓ : ℤ) ^ m • 𝟙 (AddCommGrpCat.of (ULift.{u + 1} (PadicAlgCl.integers ℓ E)))).hom a).down =
        (ℓ : PadicAlgCl.integers ℓ E) ^ m * a.down := by
    simp [zsmul_eq_mul]
  have : Mono (ShortComplex.mk _ _ (zsmul_id_comp_reductionAb.{u} ℓ E m)).f := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro a b hab
    exact ULift.ext (mul_left_cancel₀ hl ((hf a).symm.trans
      ((congrArg ULift.down hab).trans (hf b))))
  have : Epi (ShortComplex.mk _ _ (zsmul_id_comp_reductionAb.{u} ℓ E m)).g := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro c
    obtain ⟨a, ha⟩ := PadicAlgCl.integersModPowMk_surjective ℓ E m c.down
    exact ⟨ULift.up a, ULift.ext ha⟩
  refine ⟨?_⟩
  rw [ShortComplex.ab_exact_iff]
  intro a ha
  obtain ⟨b, hb⟩ := PadicAlgCl.exists_natCast_pow_mul_eq ℓ E m a.down
    (congrArg ULift.down ha)
  exact ⟨ULift.up b, ULift.ext ((hf _).trans hb)⟩

end Reduction

section ConstReduction

variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  (m : ℕ)

/-- The constant sheaf functor on the pro-étale site is additive. -/
instance constantSheaf_proEt_additive :
    (constantSheaf (Scheme.ProEt.topology X) Ab.{u + 1}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The reduction `𝒪_E → 𝒪_E ⧸ ℓ ^ m` of constant ring sheaves on the pro-étale site. -/
noncomputable abbrev constReduction :
    Sheaf.constRingSheaf (Scheme.ProEt.topology X) (ULift.{u + 1} (PadicAlgCl.integers ℓ E)) ⟶
      Sheaf.constRingSheaf (Scheme.ProEt.topology X)
        (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E m)) :=
  (constantSheaf (Scheme.ProEt.topology X) Ab.{u + 1}).map (reductionAb ℓ E m)

/-- `ℓ ^ m` vanishes in the constant ring sheaf `𝒪_E ⧸ ℓ ^ m`. -/
lemma zsmul_id_comp_constReduction :
    ((ℓ : ℤ) ^ m • 𝟙 (Sheaf.constRingSheaf (Scheme.ProEt.topology X)
      (ULift.{u + 1} (PadicAlgCl.integers ℓ E)))) ≫ constReduction X ℓ E m = 0 := by
  let F := constantSheaf (Scheme.ProEt.topology X) Ab.{u + 1}
  calc _ = F.map (((ℓ : ℤ) ^ m • 𝟙 _) ≫ reductionAb ℓ E m) := by
        rw [F.map_comp, F.map_zsmul, F.map_id]
        rfl
    _ = 0 := by rw [zsmul_id_comp_reductionAb, F.map_zero]

/-- The constant sheaf functor being exact, the reduction of constant ring sheaves is part of a
short exact sequence `0 → 𝒪_E --ℓ ^ m--> 𝒪_E → 𝒪_E ⧸ ℓ ^ m → 0`. -/
lemma shortExact_constReduction :
    (ShortComplex.mk _ _ (zsmul_id_comp_constReduction X ℓ E m)).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ ((shortExact_reductionAb ℓ E m).map_of_exact
    (constantSheaf (Scheme.ProEt.topology X) Ab.{u + 1}))
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp)

end ConstReduction

section Square

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] (m : ℕ)

/-- On condensed abelian groups, the constant-to-continuous comparison commutes with the
reduction `𝒪_E → 𝒪_E ⧸ ℓ ^ m`. -/
lemma constRingSheafToContinuousMapRingObj_comp_reduction :
    letI := PadicAlgCl.normedFieldOfAlgebra ℓ E
    Profinite.constRingSheafToContinuousMapRingObj.{u} (PadicAlgCl.integers ℓ E) ≫
      Profinite.padicIntegersRingObjToIntegersModPow ℓ E m =
    (constantSheaf (coherentTopology Profinite.{u}) Ab.{u + 1}).map (reductionAb ℓ E m) ≫
      Profinite.constRingSheafToContinuousMapRingObj.{u} (PadicAlgCl.integersModPow ℓ E m) := by
  let := PadicAlgCl.normedFieldOfAlgebra ℓ E
  simp only [Profinite.constRingSheafToContinuousMapRingObj, Sheaf.sheafifyRingPresheafIso,
    asIso_hom, Category.assoc]
  erw [← (sheafificationAdjunction (coherentTopology Profinite.{u}) Ab.{u + 1}).counit_naturality
    (Profinite.padicIntegersRingObjToIntegersModPow ℓ E m)]
  rw [← Functor.map_comp_assoc, show (constantSheaf (coherentTopology Profinite.{u})
    Ab.{u + 1}).map (reductionAb ℓ E m) = (presheafToSheaf _ _).map
      ((Functor.const _).map (reductionAb ℓ E m)) from rfl, ← Functor.map_comp_assoc]
  congr 2

/-- On the pro-étale site, the comparison of discrete with condensed coefficients commutes with
the reductions `𝒪_E → 𝒪_E ⧸ ℓ ^ m`. -/
lemma constRingSheafToCondensedRingObj_comp_integersModPowReduction (X : Scheme.{u}) :
    letI := PadicAlgCl.normedFieldOfAlgebra ℓ E
    ProEtale.constRingSheafToCondensedRingObj X (PadicAlgCl.integers ℓ E) ≫
      ProEtale.integersModPowReduction X ℓ E m =
    constReduction X ℓ E m ≫
      ProEtale.constRingSheafToCondensedRingObj X (PadicAlgCl.integersModPow ℓ E m) := by
  let := PadicAlgCl.normedFieldOfAlgebra ℓ E
  simp only [ProEtale.constRingSheafToCondensedRingObj, ProEtale.integersModPowReduction,
    ProEtale.coefficientMap, Category.assoc]
  rw [← Functor.map_comp, constRingSheafToContinuousMapRingObj_comp_reduction, Functor.map_comp,
    show constReduction X ℓ E m = (constantSheaf (Scheme.ProEt.topology X) Ab.{u + 1}).map
      (reductionAb ℓ E m) from rfl, (ProEtale.constantSheafToUpperStarToSpecZ X).naturality_assoc]
  congr 1
  rw [Functor.comp_map, ← Functor.map_comp_assoc, ProEtale.constantSheafToPointUpperStar.naturality,
    Functor.map_comp_assoc]
  rfl

end Square

section UnitComp

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [BraidedCategory C]
  {R S S' : C} [MonObj R] [MonObj S] [MonObj S'] [IsCommMonObj R] [IsCommMonObj S]
  (φ : R ⟶ S) (ψ : S ⟶ S') [IsMonHom φ] [IsMonHom ψ]

/-- If the unit of extension of scalars along `φ ≫ ψ` is an isomorphism at `M`, and the unit
along `ψ` is an isomorphism at the extension of `M` along `φ`, then the unit along `φ` is an
isomorphism at `M`. -/
theorem isIso_extendRestrictAdjunction_unit_app_of_comp (M : Mod C R)
    (h₁ : IsIso ((Mod.extendRestrictAdjunction (φ ≫ ψ)).unit.app M))
    (h₂ : IsIso ((Mod.extendRestrictAdjunction ψ).unit.app ((Mod.extendScalars φ).obj M))) :
    IsIso ((Mod.extendRestrictAdjunction φ).unit.app M) := by
  let adj₂ := (Mod.extendRestrictAdjunction φ).comp (Mod.extendRestrictAdjunction ψ)
  have key := unit_conjugateEquiv_symm (Mod.extendRestrictAdjunction (φ ≫ ψ)) adj₂
    (Mod.comapComp φ ψ).hom M
  let g := (Mod.comap ψ ⋙ Mod.comap φ).map
    (((conjugateEquiv (Mod.extendRestrictAdjunction (φ ≫ ψ)) adj₂).symm
      (Mod.comapComp φ ψ).hom).app M)
  have h₃ : IsIso (adj₂.unit.app M) := by
    have : IsIso (adj₂.unit.app M ≫ g) := by
      rw [← key]
      infer_instance
    exact IsIso.of_isIso_comp_right (adj₂.unit.app M) g
  rw [Adjunction.comp_unit_app] at h₃
  exact IsIso.of_isIso_comp_right _ ((Mod.comap φ).map
    ((Mod.extendRestrictAdjunction ψ).unit.app ((Mod.extendScalars φ).obj M)))

end UnitComp

section UnitTorsion

universe v₂ u₂

variable {C : Type u₂} [Category.{v₂} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C] [MonoidalClosed C] [IsGrothendieckAbelian.{v₂} C]
  {R S : C} [MonObj R] [MonObj S] [IsCommMonObj R] [IsCommMonObj S] {φ : R ⟶ S} [IsMonHom φ]

/-- If `0 ⟶ R --k--> R --φ--> S ⟶ 0` is short exact and `k` acts by zero on the `R`-module `M`,
then the unit `M ⟶ S ⊗_R M` of extension of scalars along `φ` is an isomorphism:
`S ⊗_R M = M ⧸ k M = M`. -/
theorem isIso_extendRestrictAdjunction_unit_app_of_zsmul (k : ℤ) (w : (k • 𝟙 R) ≫ φ = 0)
    (hφ : (ShortComplex.mk _ _ w).ShortExact) (M : Mod C R) (hM : k • 𝟙 M = 0) :
    IsIso ((Mod.extendRestrictAdjunction φ).unit.app M) := by
  obtain ⟨hex, _⟩ := Mod.exact_extendUnit k w hφ M
  have : Mono (Mod.extendUnit φ M) := hex.mono_g hM
  have : IsIso (Mod.extendUnit φ M) := isIso_of_mono_of_epi _
  rw [Mod.extendRestrictAdjunction_unit_app]
  infer_instance

variable (φ) in
omit [IsCommMonObj S] in
/-- If `k` acts by zero on the `R`-module `M`, it acts by zero on `S ⊗_R M`: extension of scalars
is additive, being a left adjoint. -/
theorem zsmul_id_extendScalars_obj_eq_zero (k : ℤ) (M : Mod C R) (hM : k • 𝟙 M = 0) :
    k • 𝟙 ((Mod.extendScalars φ).obj M) = 0 := by
  have adj := Mod.extendRestrictAdjunction φ
  have := adj.isLeftAdjoint
  have := Functor.preservesZeroMorphisms_of_isLeftAdjoint (Mod.extendScalars φ)
  have : PreservesColimitsOfSize.{0, 0} (Mod.extendScalars φ) := adj.leftAdjoint_preservesColimits
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (Mod.extendScalars φ)
  have := Functor.additive_of_preservesBinaryBiproducts (Mod.extendScalars φ)
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_zsmul, hM, Functor.map_zero]

end UnitTorsion

section Assembly

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K) (X : Scheme.{u})

/-- If `ℓ` lies in the maximal ideal of `𝒪`, then on every level of a lisse reduction system the
unit of extension of scalars from the discrete to the condensed integral coefficients is an
isomorphism. -/
theorem isIso_levelUnit_app [IsLocalRing 𝒪] {L : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪}
    (hL : IsLisseReductionSystem L) (hℓ : (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪) (n : ℕ) :
    IsIso ((levelUnit P X).app (L.obj (op n))) := by
  let := PadicAlgCl.normedFieldOfAlgebra ℓ P.stage.1
  have := P.stage.2
  have hM := discreteLevel_torsion P X hL hℓ n
  have w := ProEtale.zsmul_id_comp_integersModPowReduction X ℓ P.stage.1 (n + 1)
  have hψ := ProEtale.shortExact_integersModPowReduction X ℓ P.stage.1 (n + 1)
  have sq := constRingSheafToCondensedRingObj_comp_integersModPowReduction ℓ P.stage.1 (n + 1) X
  have w' : ((ℓ : ℤ) ^ (n + 1) • 𝟙 (discreteRing P X)) ≫
      (discreteToIntegral P X ≫ ProEtale.integersModPowReduction X ℓ P.stage.1 (n + 1)) = 0 := by
    rw [sq, ← Category.assoc, zsmul_id_comp_constReduction, zero_comp]
  have hρ : (ShortComplex.mk _ _ w').ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_ (shortExact_constReduction X ℓ P.stage.1 (n + 1))
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (asIso (ProEtale.constRingSheafToCondensedRingObj X
        (PadicAlgCl.integersModPow ℓ P.stage.1 (n + 1)))) (by simp) (by simpa using sq)
  have h₁ := isIso_extendRestrictAdjunction_unit_app_of_zsmul _ w' hρ _ hM
  have hM' := zsmul_id_extendScalars_obj_eq_zero (discreteToIntegral P X) _ _ hM
  have h₂ := isIso_extendRestrictAdjunction_unit_app_of_zsmul _ w hψ _ hM'
  exact isIso_extendRestrictAdjunction_unit_app_of_comp _ _ _ h₁ h₂

omit [Fact ℓ.Prime] in
/-- The residue characteristic lies in the maximal ideal. -/
private lemma natCast_mem_maximalIdeal [IsLocalRing 𝒪]
    (h : ℓ = ringChar (IsLocalRing.ResidueField 𝒪)) :
    (ℓ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 := by
  rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, h, ringChar.Nat.cast_ringChar]

end Assembly

/-- **Finite levels of lisse systems are discrete modules** [Bhatt–Scholze, §6.8]: on every level
of a lisse system, the unit of extension of scalars from the discrete to the condensed integral
coefficients on the pro-étale site is an isomorphism. -/
theorem levelUnitsIso : LevelUnitsIsoStatement.{u} := by
  intro k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ hchar _ P X S n
  exact isIso_levelUnit_app P X.base.left S.property (natCast_mem_maximalIdeal hchar) n.unop

end Langlands.Geometry.LambdaAdicRealization
