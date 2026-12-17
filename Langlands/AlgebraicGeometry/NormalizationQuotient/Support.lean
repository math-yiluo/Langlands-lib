import Langlands.AlgebraicGeometry.NormalizationQuotient.BaseChange
import Langlands.AlgebraicGeometry.SimultaneousNormalizationFibers
import Langlands.AlgebraicGeometry.Modules.CechDegreeOne
import Langlands.AlgebraicGeometry.Modules.CoherentClosure
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.SchemeTheoretic
import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Projective
import StacksFrontier.AlgebraicGeometry.Curves.GlueingSquishing.PushforwardCokernelVanishing
import StacksFrontier.AlgebraicGeometry.ConfinedDevissage.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant

/-! # Finiteness of the support of the normalization quotient -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.AlgebraicGeometry.NormalizationQuotient
open Modules.QuasicoherentLocal
variable {S Y Z : Scheme.{u}} (y : Y ⟶ S) (ξ : Z ⟶ Y)

lemma geometricallyReduced (hy : IsReducedCurveFamily y) (hξ : IsSimultaneousNormalization y ξ) :
    GeometricallyReduced y := by
  have : IsProper y := hy.1.isProper
  obtain ⟨_, _, _, hs, U, hi, hd⟩ := hξ
  have hs : Smooth (U.ι ≫ y) := by
    have he : U.ι ≫ y = inv (ξ ∣_ U) ≫ (ξ ⁻¹ᵁ U).ι ≫ ξ ≫ y := by
      rw [← Category.assoc (ξ ⁻¹ᵁ U).ι, ← morphismRestrict_ι, Category.assoc, IsIso.inv_hom_id_assoc]
    rw [he]
    infer_instance
  rw [geometricallyReduced_iff, geometrically_iff_forall_fiberToSpecResidueField]
  intro s
  have : IsReduced (y.fiber s) := (hy.2.2 s).1
  have : LocallyOfFiniteType (y.fiberToSpecResidueField s) := by
    change LocallyOfFiniteType (pullback.snd y (S.fromSpecResidueField s))
    infer_instance
  rw [← geometricallyReduced_iff, geometricallyReduced_iff_exists_dense_open_smooth]
  refine ⟨y.fiberι s ⁻¹ᵁ U, hd s, ?_⟩
  exact MorphismProperty.of_isPullback
    ((isPullback_morphismRestrict (pullback.fst y (S.fromSpecResidueField s)) U).paste_vert
      (IsPullback.of_hasPullback y (S.fromSpecResidueField s))) hs

lemma surjective (hξ : IsSimultaneousNormalization y ξ) : Surjective ξ := by
  obtain ⟨hp, hb, -⟩ := hξ
  have := hb.isDominant
  exact surjective_of_isDominant_of_isClosed_range ξ ξ.isClosedMap.isClosed_range

instance quotient_qc [IsFinite ξ] : (normalizationQuotient ξ).IsQuasicoherent := by
  have := isQuasicoherent_pushforward ξ (SheafOfModules.unit Z.ringCatSheaf)
  exact isQuasicoherent_cokernel (structureToPushforward ξ)

instance quotient_ft [IsFinite ξ] : (normalizationQuotient ξ).IsFiniteType :=
  Scheme.Modules.isFiniteType_cokernel (structureToPushforward ξ)
    (Stacks.FiniteMorphismProjective.isFiniteType_structurePushforward ξ)

abbrev supportIdeal [IsFinite ξ] := Scheme.Modules.schemeTheoreticSupport (normalizationQuotient ξ)

lemma outside_support [IsFinite ξ] (U : Y.Opens) [IsIso (ξ ∣_ U)] (x : Y) (hx : x ∈ U) :
    x ∉ Set.range (supportIdeal ξ).subschemeι := by
  rw [Scheme.IdealSheafData.range_subschemeι, supportIdeal,
    ← Scheme.Modules.supp_eq_support_schemeTheoreticSupport]
  refine Stacks.AlgebraicGeometry.ConfinedDevissage.notMem_supp_cokernel_of_isIso_restrict
    (structureToPushforward ξ) U ?_ x hx
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro W
  have : IsIso (ξ.app (U.ι ''ᵁ W)) :=
    Stacks.GlueSquishFactor.isIso_app_of_isIso_morphismRestrict ξ U _
      (by rintro _ ⟨z, -, rfl⟩; exact z.2)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ((ConcreteCategory.isIso_iff_bijective (ξ.app (U.ι ''ᵁ W))).mp this)

lemma support_finite [IsFinite ξ] (hy : IsReducedCurveFamily y)
    (hξ : IsSimultaneousNormalization y ξ) : IsFinite ((supportIdeal ξ).subschemeι ≫ y) := by
  have : IsProper y := hy.1.isProper
  obtain ⟨U, hi, hd⟩ := hξ.2.2.2.2
  let i := (supportIdeal ξ).subschemeι
  have : LocallyQuasiFinite (i ≫ y) := by
    rw [locallyQuasiFinite_iff_finite_preimage_singleton]
    intro s
    have : LocallyOfFiniteType (y.fiberToSpecResidueField s) := by
      change LocallyOfFiniteType (pullback.snd y (S.fromSpecResidueField s))
      infer_instance
    have : QuasiCompact (y.fiberToSpecResidueField s) := by
      change QuasiCompact (pullback.snd y (S.fromSpecResidueField s))
      infer_instance
    have : IsNoetherian (y.fiber s) :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (y.fiberToSpecResidueField s)
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (y.fiberToSpecResidueField s) }
    have hf := SimultaneousNormalization.finite_compl (hy.2.2 s).2 (y.fiberι s ⁻¹ᵁ U) (hd s)
    apply ((hf.image (y.fiberι s)).preimage i.isClosedEmbedding.injective.injOn).subset
    intro z hz
    have hm : i z ∈ Set.range (y.fiberι s) := by
      rw [y.range_fiberι]
      exact hz
    obtain ⟨x, hx⟩ := hm
    refine ⟨x, ?_, hx⟩
    exact fun h => outside_support ξ U (y.fiberι s x) h ⟨z, hx.symm⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite (i ≫ y)

lemma directImage_qc {X : Scheme.{u}} (i : X ⟶ Y) [IsAffineHom (i ≫ y)]
    (N : X.Modules) [N.IsQuasicoherent] (M : Y.Modules)
    (e : (Scheme.Modules.pushforward i).obj N ≅ M) :
    ((Scheme.Modules.pushforward y).obj M).IsQuasicoherent := by
  exact (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
    (((Scheme.Modules.pushforwardComp i y).app N).symm ≪≫
      (Scheme.Modules.pushforward y).mapIso e) (isQuasicoherent_pushforward (i ≫ y) N)

end Langlands.AlgebraicGeometry.NormalizationQuotient
