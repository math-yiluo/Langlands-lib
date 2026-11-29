import Langlands.Geometry.Analytic.GroundFieldExtensionSiteFunctors
import Langlands.Geometry.Analytic.GroundFieldExtensionQuasiEtalePullbacks
import Langlands.Geometry.Analytic.EtalePretopology
import Langlands.Geometry.Analytic.RestrictionSiteMorphismReduction
import Langlands.Geometry.Analytic.HausdorffQuasiEtalePretopology

/-! # Morphisms of ordinary analytic sites under scalar extension -/

noncomputable section

universe u u' v

namespace Langlands.Analytic.SaturatedAtlasPresentation

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open AffinoidAtlasPresentation.GroundFieldExtension

section Over

variable {C : Type*} [Category* C] {P : MorphismProperty C} {X : C}

private def isTerminal_over_of_isIso (T : P.Over ⊤ X) [IsIso T.hom] : IsTerminal T :=
  IsTerminal.ofUniqueHom
    (fun U => MorphismProperty.Over.homMk (U.hom ≫ inv T.hom)
      (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]))
    (fun U m => MorphismProperty.Over.Hom.ext
      (by change m.left = U.hom ≫ inv T.hom
          rw [← MorphismProperty.Over.w m, Category.assoc, IsIso.hom_inv_id, Category.comp_id]))

variable {D : Type*} [Category* D] {Q : MorphismProperty D} {Y : D}

private theorem flat_continuous_of_pullbacks (F : C ⥤ D) {T : C}
    (hT : IsTerminal T) (hFT : IsTerminal (F.obj T))
    (hpb : ∀ {A B U : C} (f : A ⟶ U) (g : B ⟶ U),
      ∃ (W : C) (p : W ⟶ A) (q : W ⟶ B), IsPullback p q f g ∧
        IsPullback (F.map p) (F.map q) (F.map f) (F.map g))
    (J : Precoverage C) (J' : Precoverage D)
    (hJ : ∀ ⦃U : C⦄ ⦃R : Presieve U⦄, R ∈ J U → R.map F ∈ J' (F.obj U)) :
    RepresentablyFlat F ∧ F.IsContinuous J.toGrothendieck J'.toGrothendieck := by
  have : HasTerminal C := hT.hasTerminal
  have : PreservesLimit (Functor.empty.{0} C) F :=
    preservesLimit_of_preserves_limit_cone hT
      ((isLimitMapConeEmptyConeEquiv F T).symm hFT)
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) F :=
    preservesLimitsOfShape_pempty_of_preservesTerminal F
  have : HasPullbacks C := @hasPullbacks_of_hasLimit_cospan _ _ (fun {_ _ _ f g} => by
    obtain ⟨W, p, q, hP, _⟩ := hpb f g
    exact hP.hasPullback)
  have : PreservesLimitsOfShape WalkingCospan F := ⟨fun {M} => by
    let f := M.map WalkingCospan.Hom.inl
    let g := M.map WalkingCospan.Hom.inr
    obtain ⟨W, p, q, h, h'⟩ := hpb f g
    have : PreservesLimit (cospan f g) F :=
      preservesLimit_of_preserves_limit_cone h.isLimit
        ((isLimitMapConePullbackConeEquiv F h.w).symm h'.isLimit)
    exact preservesLimit_of_iso_diagram F (diagramIsoCospan M).symm⟩
  have : PreservesFiniteLimits F := preservesFiniteLimits_of_preservesTerminal_and_pullbacks F
  have : HasFiniteLimits C := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have : RepresentablyFlat F := flat_of_preservesFiniteLimits F
  exact ⟨this, Functor.isContinuous_iff_coverPreserving.2
    (coverPreserving_toGrothendieck_of_preservesPullbacks F J _
      fun _ _ hR => Precoverage.generate_mem_toGrothendieck (hJ hR))⟩

private theorem flat_continuous_of_analyticPullbacks [P.ContainsIdentities]
    (F : P.Over ⊤ X ⥤ Q.Over ⊤ Y)
    (hpb : ∀ {A B U : P.Over ⊤ X} (f : A ⟶ U) (g : B ⟶ U),
      ∃ (W : P.Over ⊤ X) (p : W ⟶ A) (q : W ⟶ B), IsPullback p.left q.left f.left g.left)
    (hFn : ∀ ⦃W A B U : P.Over ⊤ X⦄ ⦃p : W ⟶ A⦄ ⦃q : W ⟶ B⦄ ⦃f : A ⟶ U⦄ ⦃g : B ⟶ U⦄,
      IsPullback p.left q.left f.left g.left →
        IsPullback (F.map p).left (F.map q).left (F.map f).left (F.map g).left)
    (hIso : ∀ U, IsIso U.hom → IsIso (F.obj U).hom)
    (J : Precoverage (P.Over ⊤ X)) (J' : Precoverage (Q.Over ⊤ Y))
    (hJ : ∀ ⦃U : P.Over ⊤ X⦄ ⦃R : Presieve U⦄, R ∈ J U → R.map F ∈ J' (F.obj U)) :
    RepresentablyFlat F ∧ F.IsContinuous J.toGrothendieck J'.toGrothendieck := by
  let T : P.Over ⊤ X := MorphismProperty.Over.mk ⊤ (𝟙 X) (P.id_mem X)
  have : IsIso T.hom := inferInstanceAs (IsIso (𝟙 X))
  have : IsIso (F.obj T).hom := hIso T ‹IsIso T.hom›
  refine flat_continuous_of_pullbacks F (isTerminal_over_of_isIso T)
    (isTerminal_over_of_isIso (F.obj T)) ?_ J J' hJ
  intro A B U f g
  obtain ⟨W, p, q, h⟩ := hpb f g
  exact ⟨W, p, q, isPullback_over_of_left h, isPullback_over_of_left (hFn h)⟩

end Over

variable (K : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (L : Type u') [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  (X : LocalizedCategory.{u, v, v} (K := K))

namespace EtaleSite

/-- Scalar extension of the ordinary étale site is representably flat and continuous. -/
theorem groundFieldExtension_flat_continuous :
    RepresentablyFlat (groundFieldExtension K L X) ∧
      (groundFieldExtension K L X).IsContinuous (etaleTopology X)
        (etaleTopology ((localizedFunctor K L).obj X)) := by
  refine flat_continuous_of_analyticPullbacks (groundFieldExtension K L X) ?_ ?_ ?_
    (etalePrecoverage X) (etalePrecoverage ((localizedFunctor K L).obj X)) ?_
  · intro U V W f g
    exact exists_analyticPullback K X f g
  · intro P U V W p q f g hP
    exact localizedFunctor_isPullback_of_etale K L (etale_left f) hP
  · intro U hU
    let : IsIso U.hom := hU
    exact inferInstanceAs (IsIso ((localizedFunctor K L).map U.hom))
  · intro U R hR
    exact map_groundFieldExtension_mem_precoverage K L X hR

end EtaleSite

namespace HausdorffQuasiEtaleSite

local notation "Xₗ" => Functor.obj (localizedFunctor K L) X
local notation "i" => ObjectProperty.ι (hausdorffQuasiEtaleProperty X)
local notation "iₗ" => ObjectProperty.ι (hausdorffQuasiEtaleProperty (Xₗ))

/-- The restriction of the actual extension functor to Hausdorff
quasi-étale source objects. -/
def groundFieldExtension : HausdorffQuasiEtaleSite X ⥤ HausdorffQuasiEtaleSite (Xₗ) :=
  (hausdorffQuasiEtaleProperty (Xₗ)).lift ((i) ⋙ QuasiEtaleSite.groundFieldExtension K L X)
    (fun U => hausdorff_localizedFunctor K L U.obj.left U.property)

private def isTerminal_of_structureIso {U : HausdorffQuasiEtaleSite X} [IsIso U.obj.hom] :
    IsTerminal U :=
  let t := isTerminal_over_of_isIso U.obj
  IsTerminal.ofUniqueHom
    (fun V => ObjectProperty.homMk (t.from V.obj))
    (fun V m => (i).map_injective (t.hom_ext ((i).map m) (t.from V.obj)))

/-- Scalar extension is representably flat and continuous for the
compact-probe topologies restricted to Hausdorff quasi-étale objects over a
Hausdorff base. -/
theorem groundFieldExtension_flat_continuous (hX : hausdorffProperty X) :
    RepresentablyFlat (groundFieldExtension K L X) ∧
      (groundFieldExtension K L X).IsContinuous (hausdorffQuasiEtalePretopology X).toGrothendieck
        (hausdorffQuasiEtalePretopology (Xₗ)).toGrothendieck := by
  simp only [hausdorffQuasiEtalePretopology_toGrothendieck]
  let F := groundFieldExtension K L X
  let T : HausdorffQuasiEtaleSite X :=
    ⟨MorphismProperty.Over.mk ⊤ (𝟙 X) ((quasiEtale (K := K)).id_mem X), hX⟩
  have : IsIso T.obj.hom := inferInstanceAs (IsIso (𝟙 X))
  have : IsIso (F.obj T).obj.hom :=
    inferInstanceAs (IsIso ((localizedFunctor K L).map T.obj.hom))
  refine flat_continuous_of_pullbacks F (isTerminal_of_structureIso K X (U := T))
    (isTerminal_of_structureIso L (Xₗ) (U := F.obj T)) ?_ (hausdorffQuasiEtalePrecoverage X)
    (hausdorffQuasiEtalePrecoverage (Xₗ)) ?_
  · intro A B U f g
    obtain ⟨W, p, q, hp⟩ := exists_analyticPullback f g
    exact ⟨W, p, q, pullback_of_left hp,
      pullback_of_left (localizedFunctor_isPullback_of_quasiEtale K L (quasiEtale_left f) hp)⟩
  · intro U R hR
    obtain ⟨ι, V, f, rfl⟩ := R.exists_eq_ofArrows
    have h := QuasiEtaleSite.map_groundFieldExtension_mem_precoverage K L X
      (Precoverage.mem_comap_iff.mp hR)
    change ((Presieve.ofArrows V f).map F).map (iₗ) ∈ quasiEtalePrecoverage (Xₗ) _
    simp only [Presieve.map_ofArrows] at h ⊢
    exact h

end HausdorffQuasiEtaleSite

end Langlands.Analytic.SaturatedAtlasPresentation
