import Langlands.GroupScheme.Reductive.AffinePinnedAtlasCentralCover
import Langlands.GroupScheme.Reductive.AffineSimplyConnectedCoverStatement
import Langlands.GroupScheme.Reductive.RelativeDerivedReduction

/-! # Simply connected central covers from covers of pinned models -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme

open Descent

/-- A choice of simply connected central cover for every pinned affine model with semisimple
geometric fibres, such that every isomorphism between pullbacks of two models to a common
scheme lifts to the corresponding pullbacks of their covers. -/
structure ModelCoverFamily where
  /-- The cover of a model with semisimple geometric fibres. -/
  cover : ∀ M : AffinePinnedModel.{u},
    (∀ s : M.base, IsSemisimple (geometricFiber M.group s)) → GroupScheme M.base
  /-- Its map to the model group. -/
  hom : ∀ (M : AffinePinnedModel.{u}) (hM : ∀ s : M.base, IsSemisimple (geometricFiber M.group s)),
    cover M hM ⟶ M.group
  isReductive : ∀ M hM, IsReductive (cover M hM)
  isFibrewiseSimplyConnected : ∀ M hM, IsFibrewiseSimplyConnected (cover M hM)
  isCentralIsogeny : ∀ M hM, IsCentralIsogeny (hom M hM)
  exists_lift : ∀ (M N : AffinePinnedModel.{u}) hM hN {T : Scheme.{u}} (f : T ⟶ M.base)
    (g : T ⟶ N.base) (e : M.groupOver f ≅ N.groupOver g),
    ∃ e' : (baseChange f).obj (cover M hM) ≅ (baseChange g).obj (cover N hN),
      e'.hom ≫ (baseChange g).map (hom N hN) = (baseChange f).map (hom M hM) ≫ e.hom

variable {S : Scheme.{u}} {G : GroupScheme S}

/-- The model of a pinned chart of a semisimple group scheme has semisimple geometric
fibres. -/
theorem AffinePinnedChart.model_isSemisimple (C : AffinePinnedChart G) (hG : IsReductive G)
    (hss : ∀ s : S, IsSemisimple (geometricFiber G s)) (x : C.model.base) :
    IsSemisimple (geometricFiber C.model.group x) := by
  have h := (hG.isSemisimple_baseChange hss (geometricPoint _ x ≫ C.map)).of_iso
    (baseChangeCompIso C.map (geometricPoint _ x) G).symm
  exact h.of_iso ((baseChange (geometricPoint _ x)).mapIso C.iso.symm)

namespace ModelCoverFamily

variable (F : ModelCoverFamily.{u})

/-- The chart covers of a pinned affine atlas of a semisimple group scheme, obtained from
the covers of the chart models. -/
def chartCovers (A : AffinePinnedAtlas G) (hG : IsReductive G)
    (hss : ∀ s : S, IsSemisimple (geometricFiber G s)) : A.CentralCovers where
  cover i := F.cover (A.chart i).model ((A.chart i).model_isSemisimple hG hss)
  toChart i := F.hom _ _ ≫ (A.chart i).iso.inv
  isReductive i := F.isReductive _ _
  isFibrewiseSimplyConnected i := F.isFibrewiseSimplyConnected _ _
  isCentralIsogeny i := (F.isCentralIsogeny _ _).comp_iso (A.chart i).iso.symm
  exists_lift i j T f g k hf hg := by
    obtain ⟨e, he⟩ := F.exists_lift _ _ ((A.chart i).model_isSemisimple hG hss)
      ((A.chart j).model_isSemisimple hG hss) f g
      ((A.chart i).comparison (A.chart j) f g k hf hg)
    refine ⟨e, ?_⟩
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% he]
    congr 1
    simp [AffinePinnedChart.comparison, AffinePinnedChart.identify]

include F in
/-- A family of simply connected central covers of pinned models yields a simply connected
central cover of every semisimple group scheme. -/
theorem exists_simplyConnectedCentralCover (hG : IsReductive G)
    (hss : ∀ s : S, IsSemisimple (geometricFiber G s)) :
    ∃ (C : GroupScheme S) (π : C ⟶ G),
      IsReductive C ∧ IsFibrewiseSimplyConnected C ∧ IsCentralIsogeny π :=
  (F.chartCovers (AffinePinnedAtlas.ofReductive hG) hG hss).exists_simplyConnectedCentralCover hG

include F in
/-- The existence statement over an affine base follows from a family of covers of pinned
models. -/
theorem affineSimplyConnectedCentralCover : AffineSimplyConnectedCentralCoverStatement.{u} :=
  fun _ _ _ hG hss => F.exists_simplyConnectedCentralCover hG hss

end ModelCoverFamily

end Langlands.GroupScheme
