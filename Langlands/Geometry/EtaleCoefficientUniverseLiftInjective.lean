import Langlands.Geometry.EtaleCoefficientUniverseLift
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import WeilConjectures.SixFunctors.Etale.ForgetModuleCohomology

/-!
# The coefficient universe lift preserves injective étale sheaves of modules
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

set_option autoImplicit false

namespace Langlands.Geometry.EtaleCoefficientUniverseLift

variable (R : Type u) [CommRing R]

/-- Forgetting the module structure preserves limits of every size: it is restriction of scalars
along `ℤ → R`, a right adjoint, followed by an equivalence. -/
theorem forget₂_preservesLimitsOfSize :
    PreservesLimitsOfSize.{u, u + 1} (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) := by
  have : PreservesLimitsOfSize.{u, u + 1}
      (ModuleCat.restrictScalars.{u} (Int.castRingHom R)) :=
    (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom R)).rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{u, u + 1} (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}) :=
    (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence.symm.toAdjunction.rightAdjoint_preservesLimits
  exact preservesLimits_of_natIso (ModuleCat.forget₂AddCommGrpIsoRestrictScalars R).symm

/-- Coinduction preserves limits of every size, being a right adjoint. -/
theorem coinduce_preservesLimitsOfSize :
    PreservesLimitsOfSize.{u, u + 1} (ModuleCat.coinduce R) :=
  (ModuleCat.forget₂CoinduceAdj R).rightAdjoint_preservesLimits

/-- The coefficient lift of a coinduced module is the coinduced module of the lift. -/
def coinduceLiftIso (A : AddCommGrpCat.{u}) :
    (coefficientLift R).obj ((ModuleCat.coinduce R).obj A) ≅
      (ModuleCat.coinduce (LiftRing R)).obj (AddCommGrpCat.uliftFunctor.{u + 1, u}.obj A) :=
  LinearEquiv.toModuleIso
    { toFun := fun φ => (ModuleCat.coinduceObjAddEquiv (LiftRing R) _).symm
        (AddMonoidHom.mk' (fun x => ULift.up (ModuleCat.coinduceObjAddEquiv R A φ.down x.down))
          (fun x y => by
            rw [show (x + y).down = x.down + y.down from rfl, map_add]
            rfl))
      invFun := fun ψ => ULift.up ((ModuleCat.coinduceObjAddEquiv R A).symm
        (AddMonoidHom.mk' (fun x =>
          (ModuleCat.coinduceObjAddEquiv (LiftRing R) _ ψ (ULift.up x)).down)
          (fun x y => by
            rw [show (ULift.up (x + y) : LiftRing R) = ULift.up x + ULift.up y from rfl,
              map_add]
            rfl)))
      map_add' := fun φ ψ => by
        apply (ModuleCat.coinduceObjAddEquiv (LiftRing R) _).injective
        ext x
        simp only [AddEquiv.apply_symm_apply]
        rfl
      map_smul' := fun r φ => by
        apply (ModuleCat.coinduceObjAddEquiv (LiftRing R) _).injective
        ext x
        simp only [AddEquiv.apply_symm_apply, RingHom.id_apply]
        rfl
      left_inv := fun φ => by
        apply ULift.ext
        apply (ModuleCat.coinduceObjAddEquiv R A).injective
        ext x
        simp only [AddEquiv.apply_symm_apply]
        rfl
      right_inv := fun ψ => by
        apply (ModuleCat.coinduceObjAddEquiv (LiftRing R) _).injective
        ext x
        simp only [AddEquiv.apply_symm_apply]
        rfl }

/-- The coefficient lift commutes with coinduction, naturally in the abelian group. -/
def coinduceLiftNatIso :
    ModuleCat.coinduce R ⋙ coefficientLift R ≅
      AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙ ModuleCat.coinduce (LiftRing R) :=
  NatIso.ofComponents (coinduceLiftIso R) (fun {A B} g => by
    ext φ
    apply (ModuleCat.coinduceObjAddEquiv (LiftRing R) _).injective
    ext x
    simp only [Functor.comp_obj, Functor.comp_map, ModuleCat.hom_comp, LinearMap.coe_comp,
      Function.comp_apply]
    rfl)

variable (X : Scheme.{u})

/-- On sheaves, the lift of a coinduced sheaf is the coinduced sheaf of the lift. -/
def sheafLiftCoinduceIso (J₀ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    have : PreservesLimitsOfSize.{u, u + 1} (ModuleCat.coinduce R) :=
      coinduce_preservesLimitsOfSize R
    have : X.smallEtaleTopology.HasSheafCompose (ModuleCat.coinduce R) :=
      hasSheafCompose_of_preservesLimitsOfSize X.smallEtaleTopology
    have : PreservesLimitsOfSize.{u, u + 1} AddCommGrpCat.uliftFunctor.{u + 1, u} := inferInstance
    have : X.smallEtaleTopology.HasSheafCompose AddCommGrpCat.uliftFunctor.{u + 1, u} :=
      hasSheafCompose_of_preservesLimitsOfSize X.smallEtaleTopology
    (sheafLift R X).obj ((sheafCompose X.smallEtaleTopology (ModuleCat.coinduce R)).obj J₀) ≅
      (sheafCompose X.smallEtaleTopology (ModuleCat.coinduce (LiftRing R))).obj
        ((sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).obj J₀) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (Functor.isoWhiskerLeft J₀.obj (coinduceLiftNatIso R))

/-- **The coefficient lift preserves injective sheaves.** An injective étale sheaf of `R`-modules is
a retract of the coinduced sheaf of an injective abelian sheaf; the lift of the latter is the
coinduced sheaf of the universe lift of an injective abelian sheaf, which is injective
(`AlgebraicGeometry.Scheme.etale_ulift_injective`), and coinduction preserves injectivity. -/
theorem injective_sheafLift_obj (I : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) [Injective I] :
    Injective ((sheafLift R X).obj I) := by
  have : PreservesLimitsOfSize.{u, u + 1} (ModuleCat.coinduce R) :=
    coinduce_preservesLimitsOfSize R
  have : X.smallEtaleTopology.HasSheafCompose (ModuleCat.coinduce R) :=
    hasSheafCompose_of_preservesLimitsOfSize X.smallEtaleTopology
  have : PreservesLimitsOfSize.{u, u + 1} (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) :=
    forget₂_preservesLimitsOfSize R
  have : X.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) :=
    hasSheafCompose_of_preservesLimitsOfSize X.smallEtaleTopology
  have : PreservesLimitsOfSize.{u, u + 1} AddCommGrpCat.uliftFunctor.{u + 1, u} := inferInstance
  have : X.smallEtaleTopology.HasSheafCompose AddCommGrpCat.uliftFunctor.{u + 1, u} :=
    hasSheafCompose_of_preservesLimitsOfSize X.smallEtaleTopology
  let adj₀ := Sheaf.forget₂CoinduceAdj X.smallEtaleTopology R
  let F₀ := (sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj I
  let m := adj₀.homEquiv _ _ (Injective.ι F₀)
  have : Mono m := Sheaf.mono_forget₂CoinduceAdj_homEquiv X.smallEtaleTopology R _
  let r := Injective.factorThru (𝟙 I) m
  have hr : m ≫ r = 𝟙 I := Injective.comp_factorThru _ _
  have hJ : Injective ((sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
      (Injective.under F₀)) :=
    Scheme.etale_ulift_injective X (Injective.under F₀)
  have : PreservesFiniteLimits (sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1})) :=
    Etale.preservesFiniteLimits_sheafForget₂ (LiftRing R) X
  have hK : Injective ((sheafCompose X.smallEtaleTopology (ModuleCat.coinduce (LiftRing R))).obj
      ((sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        (Injective.under F₀))) :=
    (Sheaf.forget₂CoinduceAdj X.smallEtaleTopology (LiftRing R)).map_injective _ hJ
  have hK' := Injective.of_iso (sheafLiftCoinduceIso R X (Injective.under F₀)).symm hK
  exact Retract.injective
    { i := (sheafLift R X).map m
      r := (sheafLift R X).map r
      retract := by rw [← Functor.map_comp, hr, CategoryTheory.Functor.map_id] }

end Langlands.Geometry.EtaleCoefficientUniverseLift
