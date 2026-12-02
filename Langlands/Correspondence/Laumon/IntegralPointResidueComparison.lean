import Langlands.MathlibBase
import WeilConjectures.TraceFormula.PointFiberReduction
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedComplete.Uniformizer
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ResidueFieldTransportSection

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonObj Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl
open CategoryTheory.Pretriangulated
open scoped CategoryTheory.Functor CategoryTheory.Obj ZeroObject

namespace Langlands.Henniart.Laumon

section

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : FiniteIntermediateField ℓ)

/-- The residue homomorphism in the coefficient universes of the point fibre functors. -/
def integralPointResidueHom :
    Shrink.{u + 1} (integers ℓ E.1) →+* ULift.{u + 1} (integersResidueField ℓ E.1) :=
  ULift.ringEquiv.symm.toRingHom.comp
    ((integersResidue ℓ E.1).comp (shrinkRingEquiv ℓ E.1).symm.toRingHom)

theorem integralPointResidueHom_surjective : Function.Surjective (integralPointResidueHom.{u} ℓ E) :=
  ULift.ringEquiv.symm.surjective.comp
    ((integersResidue_surjective ℓ E.1).comp (shrinkRingEquiv ℓ E.1).symm.surjective)

variable (k : Type u) [Field k]

private abbrev pointResidueCoefficients (_k : Type u) :=
  ULift.{u + 1} (integersResidueField ℓ E.1)

private abbrev integralPointResidueHomFor (_k : Type u) := integralPointResidueHom.{u} ℓ E

local notation "s₀" => (point k).left
local notation "q" => integralPointResidueHomFor ℓ E k
local notation "κ" => pointResidueCoefficients ℓ E k
local notation "Φ" => finiteCoefficientModEquivalence s₀ (integersResidueField ℓ E.1)
local notation "red" => padicIntegersToResidueField s₀ ℓ E.1

private abbrev PointResidueModules := Mod (Sheaf (ProEt.topology s₀) Ab.{u + 1})
  (residueFieldRingObj s₀ ℓ E.1)

private lemma map_constRingHom_residue (r : integers ℓ E.1) :
    letI := normedFieldOfAlgebra ℓ E.1
    Γ.map (Profinite.padicIntegersRingObjToResidueField.{u} ℓ E.1)
      (padicIntegersConstRingHom ℓ E r) =
    Profinite.continuousMapConstRingHom (integersResidueField ℓ E.1)
      (integersResidue ℓ E.1 r) :=
  Sheaf.Γ_map_ringHomΓSheafCompose _ (Profinite.continuousMapRingSheafMap
    (integersResidue ℓ E.1) (continuous_integersResidue ℓ E.1))
    _ (fun _ _ ↦ rfl) _ (fun _ _ ↦ rfl) fun _ ↦ rfl

private def pointResidueSectionsAddEquiv (M : PointResidueModules ℓ E k) :
    (pointSectionsIntegral ℓ k E).obj ((Mod.comap red).obj M) ≃+
      M.X.obj.obj (op (pointProEtTerminal k)) :=
  (Mod.regularHomAddEquiv _).trans
    (Sheaf.unitHomEvalAddEquiv (J := ProEt.topology s₀) (ProEt.isTerminalMkId s₀) M.X)

set_option maxHeartbeats 800000 in
private def pointResidueSectionsLinearEquiv (M : PointResidueModules ℓ E k) :
    (pointSectionsIntegral ℓ k E).obj ((Mod.comap red).obj M) ≃ₗ[Shrink.{u + 1} (integers ℓ E.1)]
      (ModuleCat.restrictScalars q).obj (((Φ).functor.obj M).obj.obj (op (pointProEtTerminal k))) :=
  AddEquiv.toLinearEquiv (pointResidueSectionsAddEquiv ℓ E k M) fun a x ↦ by
    let p := upperStarFromPoint s₀
    let η₀ := η[condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) s₀]
    let r := (shrinkRingEquiv ℓ E.1).symm a
    let σ := Γ.mapFunctor p (padicIntegersConstRingHom ℓ E r)
    let τ := Profinite.continuousMapConstRingHom (integersResidueField ℓ E.1) (integersResidue ℓ E.1 r)
    have h : σ.hom ≫ red = Functor.LaxMonoidal.ε p ≫ p.map τ.hom := by
      rw [Γ.mapFunctor_hom, Category.assoc, ← Functor.map_comp, ← Γ.map_hom,
        map_constRingHom_residue]
    have h₂ : Mod.globalSmul σ.hom ((Mod.comap red).obj M) =
        Mod.globalSmul (Functor.LaxMonoidal.ε p ≫ p.map τ.hom) M := by
      rw [Mod.globalSmul_comap, h]
    let x' : Mod.regular (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) s₀) ⟶
        (Mod.comap red).obj M := x
    change Sheaf.unitHomEval (J := ProEt.topology s₀) (pointProEtTerminal k)
      (η₀ ≫ (Mod.regularLift _ σ.hom ≫ x').hom) = _
    refine (congrArg (Sheaf.unitHomEval (J := ProEt.topology s₀) (pointProEtTerminal k))
      (Mod.one_comp_regularLift_comp_hom σ.hom x')).trans ?_
    refine (Sheaf.unitHomEval_comp (J := ProEt.topology s₀) (pointProEtTerminal k)
      (η₀ ≫ x'.hom) (Mod.globalSmul σ.hom ((Mod.comap red).obj M))).trans ?_
    refine (congrArg (fun g : M.X ⟶ M.X ↦ (g.hom.app (op (pointProEtTerminal k))).hom
      (Sheaf.unitHomEval (J := ProEt.topology s₀) (pointProEtTerminal k)
        (η₀ ≫ x'.hom))) h₂).trans ?_
    exact (finiteCoefficientModEquivalence_smul _ _ M (op (pointProEtTerminal k))
      (integersResidue ℓ E.1 r) _).symm

private def pointResidueSectionsComapIso :
    Mod.comap red ⋙ pointSectionsIntegral ℓ k E ≅
      (Φ).functor ⋙ (sheafSections (ProEt.topology s₀) (ModuleCat.{u + 1} κ)).obj
        (op (pointProEtTerminal k)) ⋙ ModuleCat.restrictScalars.{u + 1} q :=
  NatIso.ofComponents (fun M ↦ (pointResidueSectionsLinearEquiv ℓ E k M).toModuleIso)
    fun {M M'} g ↦ by
      ext x
      let x' : Mod.regular (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) s₀) ⟶
        (Mod.comap red).obj M := x
      refine (congrArg (Sheaf.unitHomEval (J := ProEt.topology s₀) (pointProEtTerminal k))
        (Category.assoc (η[condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) s₀])
          x'.hom g.hom).symm).trans ?_
      exact Sheaf.unitHomEval_comp (J := ProEt.topology s₀) (pointProEtTerminal k)
        (η[condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) s₀] ≫ x'.hom) g.hom

variable [IsSepClosed k]

private lemma pointResidueSections_preservesFiniteColimits :
    PreservesFiniteColimits ((sheafSections (ProEt.topology s₀) (ModuleCat.{u + 1} κ)).obj
      (op (pointProEtTerminal k))) := by
  let ev := (sheafSections (ProEt.topology s₀) (ModuleCat.{u + 1} κ)).obj (op (pointProEtTerminal k))
  let rs := ModuleCat.restrictScalars.{u + 1} q
  have : PreservesFiniteColimits ((Φ).functor ⋙ ev ⋙ rs) :=
    preservesFiniteColimits_of_natIso (pointResidueSectionsComapIso ℓ E k)
  have : PreservesFiniteColimits (ev ⋙ rs) :=
    preservesFiniteColimits_of_natIso ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Φ).counitIso (ev ⋙ rs) ≪≫ (ev ⋙ rs).leftUnitor)
  have : ReflectsFiniteColimits rs :=
    { reflects := fun _ _ _ ↦ reflectsColimitsOfShape_of_reflectsIsomorphisms }
  exact preservesFiniteColimits_of_reflects_of_preserves ev rs

private def pointResidueDerivedSectionsComapIso :
    (Mod.comap red).mapDerivedCategory ⋙ (pointSectionsIntegral ℓ k E).mapDerivedCategory ≅
      (Φ).functor.mapDerivedCategory ⋙
        ProEtale.rightDerivedGlobalSections (ModuleCat.{u + 1} κ) s₀ ⋙
        (ModuleCat.restrictScalars.{u + 1} q).mapDerivedCategory := by
  let J := ProEt.topology s₀
  let A := ModuleCat.{u + 1} κ
  letI : PreservesFiniteLimits ((sheafSections J A).obj (op (pointProEtTerminal k))) := by
    have := (constantSheafAdj J A (ProEt.isTerminalMkId s₀)).rightAdjoint_preservesLimits
    infer_instance
  letI : ((sheafSections J A).obj (op (pointProEtTerminal k))).Additive :=
    Functor.additive_of_preserves_binary_products _
  letI := pointResidueSections_preservesFiniteColimits ℓ E k
  letI : PreservesFiniteColimits (Sheaf.Γ J A) := preservesFiniteColimits_of_natIso
    (Sheaf.ΓNatIsoSheafSections J A (ProEt.isTerminalMkId s₀)).symm
  exact Functor.mapDerivedCategoryCompIso _ _ ≪≫
    Functor.mapDerivedCategoryNatIso (pointResidueSectionsComapIso ℓ E k) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm ≪≫
    Functor.isoWhiskerLeft _ ((Functor.mapDerivedCategoryCompIso _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapDerivedCategoryNatIso (Sheaf.ΓNatIsoSheafSections J A (ProEt.isTerminalMkId s₀)).symm ≪≫
          (Sheaf.Γ J A).rightDerivedFunctorIsoMapDerivedCategory.symm) _)

/-- Derived pro-étale sections at a separably closed point after derived residue reduction. -/
def pointResidueCohomology :
    DerivedCategory (PointModIntegral ℓ k E) ⥤
      DerivedCategory (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)) :=
  derivedReduction s₀ ℓ E.1 ⋙
    ProEtale.rightDerivedGlobalSections (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E.1)) s₀

local notation "R₀" => Shrink (integers ℓ E.1)

omit [IsSepClosed k] in
private theorem pointSectionsIntegral_map_uniformizer (π : integers ℓ E.1)
    (M : PointModIntegral ℓ k E) :
    (pointSectionsIntegral ℓ k E).map ((padicIntegersCenter s₀ ℓ E.1 π).app M) =
      (Linear.toCatCenter (Shrink.{u + 1} (integers ℓ E.1)) (ModuleCat.{u + 1} R₀)
        (shrinkRingEquiv ℓ E.1 π)).app ((pointSectionsIntegral ℓ k E).obj M) := by
  let r := padicIntegersRegularEndOfAlgebra s₀ ℓ E.1 π
  ext x
  let x' : 𝟙_ (PointModIntegral ℓ k E) ⟶ M := x
  change x' ≫ Mod.regularEndSMul r M =
    (pointIntegersUnitEndRingHom ℓ k E ((shrinkRingEquiv ℓ E.1).symm
      (shrinkRingEquiv ℓ E.1 π))).asHom ≫ x'
  rw [RingEquiv.symm_apply_apply, ← Mod.regularEndSMul_naturality, Mod.regularEndSMul_unit]
  rfl

end

/-- The point sections of the derived residue reduction fit into the distinguished triangle
whose first arrow is multiplication by a uniformizer on the integral point sections. The third
object is read by restriction of scalars along `integralPointResidueHom`. -/
def IntegralPointResidueTriangleStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (E : FiniteIntermediateField ℓ) (k : Type u) [Field k]
    [IsSepClosed k] (K : DerivedCategory (PointModIntegral ℓ k E)) (π : integers ℓ E.1),
    IsLocalRing.maximalIdeal (integers ℓ E.1) = Ideal.span {π} →
      let R := Shrink.{u + 1} (integers ℓ E.1)
      let M := (pointSectionsIntegral ℓ k E).mapDerivedCategory.obj K
      let U := (ModuleCat.restrictScalars.{u + 1} (integralPointResidueHom.{u} ℓ E)).mapDerivedCategory.obj
        ((pointResidueCohomology ℓ E k).obj K)
      ∃ (g : M ⟶ U) (δ : U ⟶ M⟦(1 : ℤ)⟧),
        Triangle.mk
          ((Linear.toCatCenter R (ModuleCat.{u + 1} R) (shrinkRingEquiv ℓ E.1 π)).derivedCategory.app M)
          g δ ∈ distTriang _

set_option maxHeartbeats 800000 in
theorem exists_distinguished_pointResidueCohomology :
    IntegralPointResidueTriangleStatement.{u} := by
  intro ℓ _ E k _ _ K π hπ
  let s₀ := (point k).left
  let q := integralPointResidueHomFor ℓ E k
  let κ := pointResidueCoefficients ℓ E k
  let Φ := finiteCoefficientModEquivalence s₀ (integersResidueField ℓ E.1)
  let red := padicIntegersToResidueField s₀ ℓ E.1
  let F := (pointSectionsIntegral ℓ k E).mapDerivedCategory
  let : F.IsTriangulated := inferInstanceAs (pointSectionsIntegral ℓ k E).mapDerivedCategory.IsTriangulated
  let B := (Mod.extendScalars red).leftDerivedFunctor.obj K
  obtain ⟨g, δ, hT⟩ := Mod.exists_distinguished_regularEndCenter_derivedExtendScalars
    (padicIntegersRegularEnd_hom_comp_residueField s₀ ℓ E.1 π (hπ ▸ Ideal.mem_span_singleton_self π))
    (shortExact_padicIntegersRegularEnd s₀ ℓ E.1 π hπ) K
  let : Φ.functor.Additive := Functor.additive_of_preserves_binary_products _
  let er : Φ.functor ≅ residueFieldModuleSheaf s₀ ℓ E.1 :=
    (residueFieldModuleSheafIsoOfSection s₀ ℓ E.1 (residueFieldSectionFac s₀ ℓ E.1)).symm
  let : (residueFieldModuleSheaf s₀ ℓ E.1).Additive := Functor.additive_of_iso er
  let : PreservesFiniteLimits (residueFieldModuleSheaf s₀ ℓ E.1) :=
    preservesFiniteLimits_of_natIso er
  let : PreservesFiniteColimits (residueFieldModuleSheaf s₀ ℓ E.1) :=
    preservesFiniteColimits_of_natIso er
  let e := (pointResidueDerivedSectionsComapIso ℓ E k).app B ≪≫
    (ProEtale.rightDerivedGlobalSections (ModuleCat.{u + 1} κ) s₀ ⋙
      (ModuleCat.restrictScalars.{u + 1} q).mapDerivedCategory).mapIso
      ((Functor.mapDerivedCategoryNatIso er).app B)
  refine ⟨F.map g ≫ e.hom, ?_⟩
  apply Pretriangulated.exists_distinguished_of_isos _
    (F.map_distinguished _ hT) _ _ (Iso.refl _) (Iso.refl _) e
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact CatCenter.mapDerivedCategory_map_derivedCategory_app (pointSectionsIntegral ℓ k E)
      (pointSectionsIntegral_map_uniformizer ℓ E k π) K
  · simp

end Langlands.Henniart.Laumon
