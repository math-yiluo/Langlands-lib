import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LisseTorsionModelInputs
import WeilConjectures.SixFunctors.Etale.Derived.InvertibleRestriction
import WeilConjectures.Mathlib.CategoryTheory.Sites.Point.ConstantSheaf
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseStalk
import WeilConjectures.SixFunctors.ProEtale.Adic.ConstantGlobalSections
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.WeilFundamentalRepresentationSections
import WeilConjectures.SixFunctors.ProEtale.Adic.IntegralLatticeScalarLinear
import WeilConjectures.NumberTheory.Padics.IntegersApproximation

/-!
# Constant sheaves are lattice reductions of `ℚ̄_ℓ`

Let `U` be a nonempty open of an integral scheme `C`, `ℓ` a prime and `Λ` a field of
characteristic `ℓ`. This module proves that the constant étale sheaf `Λ_U`
(`constantTorsionSheaf Λ U`) is finite locally constant and a lattice reduction
(`IsLatticeReduction`) of the constant lisse sheaf `ℚ̄_ℓ` (`ProEtale.LisseSheaf.unit ℓ`):
`constantTorsionSheaf_isFiniteLocallyConstant_isLatticeReduction`. This is the second clause of
`LisseLatticeReductionStatement`.

The lattice is `ℤ_ℓ` itself: `E = ℚ_ℓ` (the bottom intermediate field of `ℚ̄_ℓ / ℚ_ℓ`), `n = 1`,
every matrix `A g` is `1`, and `φ` is the reduction `ℤ_ℓ → 𝔽_ℓ ⊆ Λ`. Both representations are
trivial lines:

- the Galois group acts trivially on the fibre of a constant sheaf at a point with a group action
  (`Langlands.Sheaf.PointActionModules.sheafFiberRep_constantSheaf_ρ`), and the pullback of `Λ_U`
  to the generic point is constant, so the generic Galois module of `Λ_U` is the trivial
  representation on `Λ` (`torsionGenericMonodromy_constantTorsionSheaf_ρ`,
  `torsionGenericMonodromyConstantLinearEquiv`);
- the fundamental group acts trivially on the stalks of the pullback of `ℚ̄_ℓ`, which is again
  `ℚ̄_ℓ`, a line (`ProEtale.LisseMonodromy.rep_upperStar_unit`,
  `ProEtale.LisseMonodromy.finrank_stalkSpace_upperStar_unit`), so the generic monodromy of `ℚ̄_ℓ`
  is the trivial representation on a line (`genericMonodromy_unit_representation`,
  `finrank_genericMonodromy_unit`).
-/

noncomputable section

universe w v u u'

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Sheaf.PointActionModules

open GrothendieckTopology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (Φ : Point.{w} J)
  {G : Type u'} [Group G] (act : G →* End Φ.fiber)

/-- The group acts trivially on the fibre of a constant presheaf. -/
lemma fiberAct_const {A : Type*} [Category A] [HasColimitsOfSize.{w, w} A] (M : A) (σ : G) :
    fiberAct Φ act ((Functor.const Cᵒᵖ).obj M) σ = 𝟙 _ :=
  Φ.presheafFiber_hom_ext fun X x ↦ by
    rw [toPresheafFiber_fiberAct, Category.comp_id, ← cancel_mono (Φ.presheafFiberConstIso M).hom,
      Point.toPresheafFiber_presheafFiberConstIso_hom,
      Point.toPresheafFiber_presheafFiberConstIso_hom]

section rep

variable (Λ : Type w) [CommRing Λ]

/-- If two sheaves are isomorphic and `σ` acts trivially on the fibre of one, it acts trivially
on the fibre of the other. -/
lemma sheafFiberRep_ρ_eq_one_of_iso {F F' : Sheaf J (ModuleCat.{w} Λ)} (e : F ≅ F') (σ : G)
    (h : ((sheafFiberRep Φ act Λ).obj F').ρ σ = 1) :
    ((sheafFiberRep Φ act Λ).obj F).ρ σ = 1 := by
  refine LinearMap.ext fun v ↦ ?_
  let e' := (sheafFiberRep Φ act Λ).mapIso e
  have h1 := Rep.hom_comm_apply e'.hom σ v
  rw [h, Module.End.one_apply] at h1
  rw [Module.End.one_apply]
  have key (x : (sheafFiberRep Φ act Λ).obj F) : e'.inv.hom (e'.hom.hom x) = x :=
    Rep.inv_hom_apply _ _ e' x
  have h2 := congrArg e'.inv.hom h1
  rwa [key, key] at h2

variable [HasWeakSheafify J (ModuleCat.{w} Λ)] [J.WEqualsLocallyBijective (ModuleCat.{w} Λ)]
  [LocallySmall.{w} C]

/-- The group acts trivially on the fibre of a constant sheaf of `Λ`-modules: the fibre map of
the sheafification `M ⟶ M_C` of the constant presheaf is an isomorphism and intertwines the
actions, which is trivial on the fibre of the constant presheaf. -/
lemma fiberAct_constantSheaf (M : ModuleCat.{w} Λ) (σ : G) :
    fiberAct Φ act ((constantSheaf J (ModuleCat.{w} Λ)).obj M).obj σ = 𝟙 _ := by
  have := Point.isIso_presheafFiber_map_toSheafify_const (A := ModuleCat.{w} Λ)
    (FA := fun M N : ModuleCat.{w} Λ ↦ M →ₗ[Λ] N) (CA := fun M : ModuleCat.{w} Λ ↦ M) Φ M
  have h := presheafFiber_map_fiberAct Φ act (toSheafify J ((Functor.const Cᵒᵖ).obj M)) σ
  rw [fiberAct_const, Category.id_comp] at h
  change fiberAct Φ act (sheafify J ((Functor.const Cᵒᵖ).obj M)) σ = 𝟙 _
  rw [← IsIso.inv_hom_id_assoc (Φ.presheafFiber.map (toSheafify J ((Functor.const Cᵒᵖ).obj M)))
    (fiberAct Φ act _ σ), h, IsIso.inv_hom_id]

/-- The representation of `G` on the fibre of a constant sheaf of `Λ`-modules is trivial. -/
lemma sheafFiberRep_constantSheaf_ρ (M : ModuleCat.{w} Λ) (σ : G) :
    ((sheafFiberRep Φ act Λ).obj ((constantSheaf J (ModuleCat.{w} Λ)).obj M)).ρ σ = 1 := by
  change (fiberAct Φ act ((constantSheaf J (ModuleCat.{w} Λ)).obj M).obj σ).hom = 1
  rw [fiberAct_constantSheaf Φ act Λ]
  rfl

end rep

end Langlands.Sheaf.PointActionModules

namespace AlgebraicGeometry.ProEtale.LisseMonodromy

variable {l : ℕ} [Fact l.Prime] {Y : Scheme.{u}} {Ω : Type u} [Field Ω]
  (M : LisseMonodromy l Y Ω)

/-- If two lisse sheaves are isomorphic and an element of `π₁(Y, t)` acts trivially on the stalk
of one, it acts trivially on the stalk of the other. -/
lemma rep_eq_one_of_iso (t : Spec (.of (AlgebraicClosure Ω)) ⟶ Y) {G H : LisseSheaf l Y}
    (e : G ≅ H) (g : Aut (Scheme.FiniteEtale.fiber t)) (h : M.rep t H g = 1) :
    M.rep t G g = 1 := by
  refine LinearMap.ext fun v ↦ ?_
  let e' := (WeilCoefficients.toModuleCat l).mapIso ((lisseStalk l t).mapIso e)
  have h1 := M.rep_naturality t e.hom g v
  rw [h, Module.End.one_apply] at h1
  rw [Module.End.one_apply]
  have key (x : StalkSpace t G) : e'.inv.hom
      (((WeilCoefficients.toModuleCat l).map ((lisseStalk l t).map e.hom)).hom x) = x :=
    ModuleCat.inv_hom_apply e' x
  have h2 := congrArg e'.inv.hom h1
  rwa [key, key] at h2

/-- The pullback of the constant lisse sheaf `ℚ̄_ℓ` is the constant lisse sheaf `ℚ̄_ℓ`. -/
noncomputable def upperStarUnitIso {X : Scheme.{u}} (f : X ⟶ Y) :
    (LisseSheaf.unit l : LisseSheaf l Y).upperStar l f ≅ LisseSheaf.unit l :=
  ObjectProperty.isoMk _ (adicUpperStarUnitIso l f)

/-- The monodromy acts trivially on the stalk of the pullback of `ℚ̄_ℓ`. -/
lemma rep_upperStar_unit {X : Scheme.{u}} (M : LisseMonodromy l X Ω) (f : X ⟶ Y)
    (t : Spec (.of (AlgebraicClosure Ω)) ⟶ X) (g : Aut (Scheme.FiniteEtale.fiber t)) :
    M.rep t ((LisseSheaf.unit l : LisseSheaf l Y).upperStar l f) g = 1 :=
  M.rep_eq_one_of_iso t (upperStarUnitIso f) g (LinearMap.ext fun x ↦ M.rep_unit t g x)

/-- The stalk of the pullback of `ℚ̄_ℓ` at a geometric point is a line. -/
lemma finrank_stalkSpace_upperStar_unit {X : Scheme.{u}} (f : X ⟶ Y)
    (t : Spec (.of (AlgebraicClosure Ω)) ⟶ X) :
    Module.finrank (PadicAlgCl l)
      (StalkSpace t ((LisseSheaf.unit l : LisseSheaf l Y).upperStar l f)) = 1 :=
  (((WeilCoefficients.toModuleCat l).mapIso
    ((lisseStalk l t).mapIso (upperStarUnitIso f))).toLinearEquiv.finrank_eq).trans
    (finrank_globalSections_upperStar_adicConstantSheaf t)

end AlgebraicGeometry.ProEtale.LisseMonodromy

namespace Langlands.Henniart.Laumon

open Langlands.Sheaf.PointActionModules

section ConstantLatticeReduction

variable (Λ : Type (u + 1)) [Field Λ] {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U]

/-- The Galois group acts trivially on the generic Galois module of the constant sheaf `Λ_U`. -/
lemma torsionGenericMonodromy_constantTorsionSheaf_ρ
    (σ : Gal(SeparableClosure C.functionField/C.functionField)) :
    (torsionGenericMonodromy Λ U (constantTorsionSheaf Λ U)).ρ σ = 1 :=
  sheafFiberRep_ρ_eq_one_of_iso _ _ Λ
    ((Scheme.upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) (curveGenericPoint C U)).app
      (ModuleCat.of Λ Λ)) σ
    (sheafFiberRep_constantSheaf_ρ
      (Scheme.galoisPoint C.functionField (SeparableClosure C.functionField))
      (Scheme.galoisPointAct C.functionField (SeparableClosure C.functionField)) Λ
      (ModuleCat.of Λ Λ) σ)

/-- The generic Galois module of the constant sheaf `Λ_U` is `Λ`. -/
noncomputable def torsionGenericMonodromyConstantLinearEquiv :
    torsionGenericMonodromy Λ U (constantTorsionSheaf Λ U) ≃ₗ[Λ] Λ :=
  (((Scheme.galoisPoint C.functionField (SeparableClosure C.functionField)).sheafFiber.mapIso
      ((Scheme.upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) (curveGenericPoint C U)).app
        (ModuleCat.of Λ Λ))) ≪≫
    (Scheme.galoisPoint C.functionField
      (SeparableClosure C.functionField)).sheafFiberConstantSheafIso
      (ModuleCat.of Λ Λ)).toLinearEquiv

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The Galois group acts trivially on the generic monodromy of the constant lisse sheaf. -/
lemma genericMonodromy_unit_representation
    (g : Gal(SeparableClosure C.functionField/C.functionField)) :
    (genericMonodromy C U ℓ (ProEtale.LisseSheaf.unit ℓ)).representation g = 1 :=
  (ProEtale.universalLisseMonodromy ℓ (Spec (.of C.functionField))
    (SeparableClosure C.functionField)).rep_upperStar_unit (curveGenericPoint C U)
    (fieldGeometricPoint C.functionField (SeparableClosure C.functionField)) _

/-- The generic monodromy of the constant lisse sheaf is a line. -/
lemma finrank_genericMonodromy_unit :
    Module.finrank (PadicAlgCl ℓ) (genericMonodromy C U ℓ (ProEtale.LisseSheaf.unit ℓ)) = 1 :=
  ProEtale.LisseMonodromy.finrank_stalkSpace_upperStar_unit (curveGenericPoint C U)
    (fieldGeometricPoint C.functionField (SeparableClosure C.functionField))

/-- **The constant sheaf `Λ_U` is a lattice reduction of `ℚ̄_ℓ`**, for a field `Λ` of
characteristic `ℓ`: take `E = ℚ_ℓ`, `n = 1`, `A g = 1` and `φ : ℤ_ℓ → 𝔽_ℓ ⊆ Λ`. -/
theorem isLatticeReduction_constantTorsionSheaf (hΛ : ringChar Λ = ℓ) :
    IsLatticeReduction Λ U ℓ (ProEtale.LisseSheaf.unit ℓ) (constantTorsionSheaf Λ U) := by
  have : CharP Λ ℓ := ringChar.of_eq hΛ
  let eκ : ℤ_[ℓ] ≃+*
      PadicAlgCl.integers ℓ (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) :=
    RingEquiv.ofBijective (PadicAlgCl.integersPadicIntHom ℓ _)
      ⟨PadicAlgCl.injective_integersPadicIntHom ℓ ⊥,
        PadicAlgCl.surjective_integersPadicIntHom_bot ℓ⟩
  let φ := ((ZMod.castHom (dvd_refl ℓ) Λ).comp PadicInt.toZMod).comp eκ.symm.toRingHom
  refine ⟨⊥, inferInstance, φ, 1,
    Module.finBasisOfFinrankEq _ _ (finrank_genericMonodromy_unit U ℓ),
    (Module.Basis.singleton (Fin 1) Λ).map (torsionGenericMonodromyConstantLinearEquiv Λ U).symm,
    fun _ ↦ 1, fun g ↦ ⟨?_, ?_⟩⟩
  · rw [genericMonodromy_unit_representation, LinearMap.toMatrix_one,
      Matrix.map_one _ (by simp) (by simp)]
  · rw [torsionGenericMonodromy_constantTorsionSheaf_ρ, LinearMap.toMatrix_one,
      Matrix.map_one _ (map_zero _) (map_one _)]

/-- **Constant sheaves are finite locally constant lattice reductions of `ℚ̄_ℓ`** (the second
clause of `LisseLatticeReductionStatement`): for a field `Λ` of characteristic `ℓ`, the constant
sheaf `Λ_U` is finite locally constant and a lattice reduction of the constant lisse sheaf
`ℚ̄_ℓ`. -/
theorem constantTorsionSheaf_isFiniteLocallyConstant_isLatticeReduction (hΛ : ringChar Λ = ℓ) :
    Scheme.IsFiniteLocallyConstantSheaf (constantTorsionSheaf Λ U) ∧
      IsLatticeReduction Λ U ℓ (ProEtale.LisseSheaf.unit ℓ) (constantTorsionSheaf Λ U) :=
  ⟨inferInstance, isLatticeReduction_constantTorsionSheaf Λ U ℓ hΛ⟩

end ConstantLatticeReduction

end Langlands.Henniart.Laumon
