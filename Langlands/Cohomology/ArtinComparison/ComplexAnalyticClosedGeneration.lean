import Langlands.Cohomology.ArtinComparison.ComplexAnalyticClosedPushforward
import Langlands.Cohomology.ArtinComparison.ComplexClosedQuotient
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! # Transfer of stalk generators along a closed analytic immersion -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace Langlands.Cohomology.ArtinComparison

variable {X Y : Over (Spec (.of ℂ))} (i : X ⟶ Y) [IsClosedImmersion i.left]

/-- The essential image of closed analytic direct image consists of modules annihilated
by the ideal of holomorphic functions which restrict to zero. -/
theorem complexModulePushforward_essImage_iff (M : SheafOfModules.{0} (complexHolomorphicRings Y)) :
    (complexModulePushforward i).essImage M ↔
      ∀ (U : Opens (complexPoints Y)) (a : (complexHolomorphicRings Y).obj.obj (op U)),
        (complexHolomorphicRingMap i).hom.app (op U) a = 0 →
        ∀ m : M.val.obj (op U), a • m = 0 :=
  (complexClosedQuotient i).modulePushforward_essImage_iff M

private theorem injective_analyticModule_app_of_mono
    {M N : SheafOfModules.{0} (complexHolomorphicRings Y)} (f : M ⟶ N) [Mono f]
    (U : Opens (complexPoints Y)) : Function.Injective (f.val.app (op U)) := by
  have : Mono ((SheafOfModules.evaluation (complexHolomorphicRings Y) (op U)).map f) :=
    Functor.map_mono _ f
  exact (ModuleCat.mono_iff_injective _).1 this

/-- Closed analytic restriction followed by direct image is a quotient of the original
module. -/
theorem epi_complexModulePullbackPushforward_unit_app
    (M : SheafOfModules.{0} (complexHolomorphicRings Y)) :
    Epi ((complexModulePullbackPushforwardAdjunction i).unit.app M) := by
  let P := complexModulePushforward i
  let A := complexModulePullbackPushforwardAdjunction i
  let η := A.unit.app M
  have := (fullyFaithfulComplexModulePushforward i).full
  have hT := (complexModulePushforward_essImage_iff i _).mp
    (P.obj_mem_essImage ((complexModulePullback i).obj M))
  have hE : P.essImage (Abelian.image η) := by
    apply (complexModulePushforward_essImage_iff i _).mpr
    intro U a ha m
    apply injective_analyticModule_app_of_mono (Abelian.image.ι η) U
    rw [map_smul, map_zero]
    exact hT U a ha _
  obtain ⟨E, ⟨e⟩⟩ := hE
  obtain ⟨v, hv⟩ := P.map_surjective (e.hom ≫ Abelian.image.ι η)
  obtain ⟨u, hu⟩ := (A.homEquiv M E).surjective (Abelian.factorThruImage η ≫ e.inv)
  rw [Adjunction.homEquiv_unit] at hu
  have he : η ≫ P.map (u ≫ v) = η := by
    rw [Functor.map_comp, ← Category.assoc, hu, hv, Category.assoc, Iso.inv_hom_id_assoc]
    exact Abelian.image.fac η
  have huv : u ≫ v = 𝟙 _ := (A.homEquiv M _).injective (by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, he, P.map_id]
    exact (Category.comp_id (A.unit.app M)).symm)
  have hfac : (P.map u ≫ e.hom) ≫ Abelian.image.ι η = 𝟙 _ := by
    rw [Category.assoc, ← hv, ← P.map_comp, huv, P.map_id]
  have : Epi (Abelian.image.ι η) := epi_of_epi_fac hfac
  change Epi η
  rw [← Abelian.image.fac η]
  exact epi_comp _ _

/-- A finite family generating a stalk on a closed subscheme gives a family of the
same size generating the stalk of its analytic direct image at the image point. -/
def ComplexAnalyticClosedGenerationStatement : Prop :=
  ∀ {X Y : Over (Spec (.of ℂ))} (i : X ⟶ Y) [IsClosedImmersion i.left]
    (x : complexPoints X) (r : ℕ) {G : SheafOfModules.{0} (complexHolomorphicRings X)}
    (g : SheafOfModules.free (Fin r) ⟶ G),
    Function.Surjective (SheafOfModules.stalkMap (complexHolomorphicRings X) x g).hom →
      ∃ (g' : SheafOfModules.free (Fin r) ⟶ (complexModulePushforward i).obj G),
        Function.Surjective (SheafOfModules.stalkMap (complexHolomorphicRings Y)
          (complexPointMap i x) g').hom

set_option backward.isDefEq.respectTransparency false in
/-- Adjunction transposes the generating morphism through the quotient unit. -/
theorem complexAnalyticClosedGeneration : ComplexAnalyticClosedGenerationStatement := by
  intro X Y i hi x r G g hg
  let A := complexModulePullbackPushforwardAdjunction i
  let E := SheafOfModules.free (R := complexHolomorphicRings Y) (Fin r)
  let e : (complexModulePullback i).obj E ≅ SheafOfModules.free (Fin r) :=
    SheafOfModules.pullbackObjFreeIso (complexHolomorphicRingMap i) (Fin r)
  refine ⟨A.homEquiv E G (e.hom ≫ g), ?_⟩
  let T := SheafOfModules.stalkFunctor (complexHolomorphicRings X) x
  have h : Function.Surjective (T.map (e.hom ≫ g)).hom := by
    rw [T.map_comp, ModuleCat.hom_comp]
    exact hg.comp (ConcreteCategory.bijective_of_isIso (T.map e.hom)).surjective
  have hp := (surjective_stalkMap_complexModulePushforward_iff i
    (complexClosedQuotient i).isClosedEmbedding.isInducing x (e.hom ≫ g)).2 h
  have hη := (SheafOfModules.epi_iff_surjective_stalkMap (A.unit.app E)).mp
    (epi_complexModulePullbackPushforward_unit_app i E) (complexPointMap i x)
  let S := SheafOfModules.stalkFunctor (complexHolomorphicRings Y) (complexPointMap i x)
  rw [Adjunction.homEquiv_unit]
  change Function.Surjective (S.map (A.unit.app E ≫ (complexModulePushforward i).map
    (e.hom ≫ g))).hom
  rw [S.map_comp, ModuleCat.hom_comp]
  exact hp.comp hη

end Langlands.Cohomology.ArtinComparison
