import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicLocalStalk
import Mathlib.RingTheory.Nakayama
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.FiniteType
import StacksFrontier.Topology.Sheaves.RingedSpace.StalkModulePullback

/-! # Lifting stalk generators from a quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Langlands.Cohomology.ArtinComparison

private theorem finite_complexAnalyticStalk {Y : Over (Spec (.of ℂ))}
    (F : SheafOfModules.{0} (complexHolomorphicRings Y)) [F.IsFiniteType]
    (x : complexPoints Y) :
    Module.Finite ((complexHolomorphicRings Y).presheaf.stalk x)
      (SheafOfModules.stalkObj (complexHolomorphicRings Y) x F : Type) := by
  let R := complexHolomorphicPresheaf Y
  let M := TopCat.Presheaf.stalk (X := complexPoints Y) F.val.presheaf x
  let : Module (R.stalk x) M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier F.val x
  let : Module.Finite (R.stalk x) M :=
    _root_.SheafOfModules.finite_stalk (complexHolomorphicSheaf Y) F x
  let e : (TopCat.Presheaf.stalk (C := RingCat) (X := complexPoints Y)
      (complexHolomorphicRings Y).obj x : Type) ≃+*
      (R.stalk x : Type) := SemilinearStalk.commStalkRingEquiv R x
  let f : (M : Type) →ₛₗ[e.symm.toRingHom]
      (SheafOfModules.stalkObj (complexHolomorphicRings Y) x F : Type) :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun a m => by
        change a • m = e.symm a • m
        have h := SemilinearStalk.comm_smul_eq R x F.val (e.symm a) m
        change e (e.symm a) • m = e.symm a • m at h
        rw [e.apply_symm_apply] at h
        exact h }
  exact Module.Finite.of_surjective f fun m => ⟨m, rfl⟩

private theorem sectionsMap_surjective_of_surjective_app_top {X : TopCat.{0}}
    {R : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{0}}
    {F G : SheafOfModules.{0} R} (q : F ⟶ G)
    (hq : Function.Surjective (q.val.app (op ⊤))) :
    Function.Surjective (SheafOfModules.sectionsMap q) := by
  intro s
  obtain ⟨t, ht⟩ := hq (s.eval (op ⊤))
  let restrict (U : (Opens X)ᵒᵖ) : op ⊤ ⟶ U := (homOfLE le_top).op
  let lift : F.sections := PresheafOfModules.sectionsMk
    (fun U => F.val.map (restrict U) t)
    (fun {_ _} i => by rw [← F.val.map_comp_apply]; rfl)
  refine ⟨lift, PresheafOfModules.sections_ext _ _ fun U => ?_⟩
  change q.val.app U (F.val.map (restrict U) t) = s.eval U
  rw [PresheafOfModules.naturality_apply, ht, PresheafOfModules.sections_property]

/-- Generators of a quotient stalk lift across a surjective map on global sections when
its kernel on that stalk consists of multiples of a nonunit germ. -/
def ComplexAnalyticStalkLiftingStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ)))
    {F G : SheafOfModules.{0} (complexHolomorphicRings Y)} (q : F ⟶ G)
    (x : complexPoints Y) (r : ℕ) (g : SheafOfModules.free (Fin r) ⟶ G),
    F.IsFiniteType → Function.Surjective (q.val.app (op ⊤)) →
    Function.Surjective (SheafOfModules.stalkMap (complexHolomorphicRings Y) x g).hom →
    (∃ a : (complexHolomorphicRings Y).presheaf.stalk x, ¬ IsUnit a ∧
      ∀ v : SheafOfModules.stalkObj (complexHolomorphicRings Y) x F,
        SheafOfModules.stalkMap (complexHolomorphicRings Y) x q v = 0 →
        ∃ w : SheafOfModules.stalkObj (complexHolomorphicRings Y) x F, a • w = v) →
    ∃ f : SheafOfModules.free (Fin r) ⟶ F, f ≫ q = g ∧
      Function.Surjective (SheafOfModules.stalkMap (complexHolomorphicRings Y) x f).hom

/-- The lifts of the generating sections still generate the stalk by Nakayama's lemma. -/
theorem complexAnalyticStalkLifting : ComplexAnalyticStalkLiftingStatement := by
  classical
  intro Y F G q x r g hF hq hg ⟨a, ha, hker⟩
  choose t ht using fun i : Fin r =>
    sectionsMap_surjective_of_surjective_app_top q hq (G.freeHomEquiv g i)
  let f : SheafOfModules.free (Fin r) ⟶ F := F.freeHomEquiv.symm t
  have hfq : f ≫ q = g := by
    change F.freeHomEquiv.symm t ≫ q = g
    rw [SheafOfModules.freeHomEquiv_symm_comp, funext ht, Equiv.symm_apply_apply]
  refine ⟨f, hfq, ?_⟩
  let R := complexHolomorphicRings Y
  let S := TopCat.Presheaf.stalk (C := RingCat.{0}) (X := complexPoints Y) R.obj x
  let E : SheafOfModules R ⥤ ModuleCat.{0} S := SheafOfModules.stalkFunctor R x
  let Fx : ModuleCat.{0} S := E.obj F
  let fx := (E.map f).hom
  let qx := (E.map q).hom
  let : CommRing S := Stacks.RingedSpace.stalkCommRing (complexHolomorphicPresheaf Y) x
  let : IsLocalRing S := complexHolomorphicStalkIsLocal Y x
  let : Module S (Fx : Type) := Fx.isModule
  let I := IsLocalRing.maximalIdeal S
  let : Module.Finite S (Fx : Type) := finite_complexAnalyticStalk F x
  have hcomp : Function.Surjective (qx.comp fx) := by
    change Function.Surjective ((E.map q).hom.comp (E.map f).hom)
    rwa [← ModuleCat.hom_comp, ← E.map_comp, hfq]
  have htop : (⊤ : Submodule S Fx) ≤ fx.range ⊔ I • (⊤ : Submodule S Fx) := by
    intro v _
    obtain ⟨u, hu⟩ := hcomp (qx v)
    have he : qx (v - fx u) = 0 := by
      change qx (fx u) = qx v at hu
      rw [map_sub, hu, sub_self]
    obtain ⟨w, hw⟩ : ∃ w : Fx, (a : S) • w = v - fx u :=
      hker (v - fx u) he
    have hsmall : v - fx u ∈ I • (⊤ : Submodule S Fx) :=
      hw ▸ Submodule.smul_mem_smul ((IsLocalRing.mem_maximalIdeal a).mpr ha)
        (Submodule.mem_top (R := S) (x := w))
    have hv : fx u + (v - fx u) = v := by abel
    exact hv ▸ Submodule.add_mem_sup (LinearMap.mem_range_self fx u) hsmall
  change Function.Surjective fx
  have hrange : (⊤ : Submodule S Fx) ≤ fx.range :=
    Submodule.le_of_le_smul_of_le_jacobson_bot
      (Module.finite_def.mp inferInstance) (IsLocalRing.maximalIdeal_le_jacobson ⊥) htop
  exact LinearMap.range_eq_top.mp (top_unique hrange)

end Langlands.Cohomology.ArtinComparison
