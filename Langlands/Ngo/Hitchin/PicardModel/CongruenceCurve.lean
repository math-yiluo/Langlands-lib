import Langlands.Ngo.Hitchin.PicardModel.CongruenceMark
import Langlands.Ngo.Hitchin.PicardModel.MarkedReduction
import Langlands.AlgebraicGeometry.SmoothNormalDomainStalks
import Langlands.AlgebraicGeometry.SimultaneousNormalizationDimension
import Langlands.GroupScheme.ReducedBaseSmooth.DimensionBridge
import Langlands.Ngo.Hitchin.PicardModelComponents

/-! # Finite congruence marks for models on a smooth proper curve -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open Langlands.AlgebraicGeometry (isIntegral_of_smooth_geometricallyConnected)
open Langlands.AlgebraicGeometry.SimultaneousNormalization (finite_compl)

namespace Langlands.Ngo.Hitchin.CongruenceLift
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyConnected X.hom]

omit [GeometricallyConnected X.hom] in
private theorem finite_mark [IsIntegral X.left] (A : X.left.IdealSheafData)
    (ha : genericPoint X.left ∉ A.support) : IsFinite (A.subschemeι ≫ X.hom) := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := (quasiCompact_iff_compactSpace X.hom).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  let U : X.left.Opens := A.support.compl
  have hd : Dense (U : Set X.left) := U.isOpen.dense ⟨genericPoint X.left, ha⟩
  have hdim : topologicalKrullDim X.left = 1 := by
    simpa using ReducedBaseSmooth.topologicalKrullDim_eq_of_smoothOfRelativeDimension k _ X.hom 1
  have hr : (Set.range A.subschemeι).Finite := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact (finite_compl hdim U hd).subset (fun _ hx h => h hx)
  have : Finite (Set.range A.subschemeι) := hr
  have : Finite A.subscheme := Finite.of_injective (Set.rangeFactorization A.subschemeι)
    (Set.rangeFactorization_injective.mpr A.subschemeι.isClosedEmbedding.injective)
  have : LocallyQuasiFinite (A.subschemeι ≫ X.hom) :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ => Set.toFinite _
  exact IsFinite.of_locallyQuasiFinite _

private theorem underlying_iso {S : Scheme.{u}} {A B : CommGroupScheme S} (f : A ⟶ B)
    [IsIso f] : IsIso (CommGroupScheme.groupHom f).hom.hom :=
  ⟨⟨(CommGroupScheme.groupHom (inv f)).hom.hom,
     congrArg (fun g => (CommGroupScheme.groupHom g).hom.hom) (IsIso.hom_inv_id f),
     congrArg (fun g => (CommGroupScheme.groupHom g).hom.hom) (IsIso.inv_hom_id f)⟩⟩

variable {J K : CommGroupScheme X.left} [IsAffineHom J.X.hom] [IsAffineHom K.X.hom]
    [Smooth J.X.hom] (i : J ⟶ K)

/-- A finite closed mark sufficient for unique lifting on every flat test. -/
theorem curve_mark {V : X.left.Opens} (hn : (V : Set X.left).Nonempty)
    (hi : IsIso ((CommGroupScheme.baseChange V.ι).map i)) :
    ∃ (Z : Over (Spec (.of k))) (z : Z ⟶ X), IsClosedImmersion z.left ∧
      IsFinite Z.hom ∧ Flat Z.hom ∧ LocallyOfFinitePresentation Z.hom ∧
      Lifting z.left (CommGroupScheme.groupHom i).hom.hom := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : IsIntegral X.left := isIntegral_of_smooth_geometricallyConnected X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := (quasiCompact_iff_compactSpace X.hom).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  have : IsIso ((Over.pullback V.ι).map (CommGroupScheme.groupHom i).hom.hom) :=
    underlying_iso ((CommGroupScheme.baseChange V.ι).map i)
  obtain ⟨A, ha, hL⟩ := exists_mark hn (of_iso (i := (CommGroupScheme.groupHom i).hom.hom) V)
  have hf := finite_mark X A ha
  refine ⟨Over.mk (A.subschemeι ≫ X.hom), Over.homMk A.subschemeι rfl,
    (inferInstance : IsClosedImmersion A.subschemeι), hf, ?_, ?_, hL⟩
  · change Flat (A.subschemeι ≫ X.hom)
    infer_instance
  · change LocallyOfFinitePresentation (A.subschemeι ≫ X.hom)
    infer_instance

open MarkedReduction

/-- The remaining comparison consists of two torsor assertions for a finite
closed mark with congruence lifting. -/
theorem picard_of_reductions
    (h : ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (.of k)))
      [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
      {J K : CommGroupScheme X.left}
      [IsAffineHom J.X.hom] [Smooth J.X.hom] [GeometricallyConnected J.X.hom]
      [IsAffineHom K.X.hom] [Smooth K.X.hom] [GeometricallyConnected K.X.hom]
      (i : J ⟶ K) {Z : Over (Spec (.of k))} (z : Z ⟶ X) [IsClosedImmersion z.left]
      [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom],
      Lifting z.left (CommGroupScheme.groupHom i).hom.hom → FibreLifts z i ∧ Determines z i) :
    PicardModelComponentsStatement.{u} := by
  intro k _ _ X _ _ _ J K _ _ _ _ _ _ i V hn hi
  obtain ⟨Z, z, _, _, _, _, hl⟩ := curve_mark X i hn hi
  obtain ⟨hf, hd⟩ := h X i z hl
  exact MarkedReduction.bijective z i hf hd

end Langlands.Ngo.Hitchin.CongruenceLift
