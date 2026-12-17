import Langlands.Ngo.Hitchin.DeltaGeneric
import Langlands.Ngo.Hitchin.CameralNormalizationReduction
import Langlands.AlgebraicGeometry.CurveNormalizationProof
import Langlands.AlgebraicGeometry.FlatProperEquivalenceRelationQuotientReductionProof
import Langlands.AlgebraicGeometry.NormalizationQuotient.DirectImage
import Langlands.AlgebraicGeometry.NormalizationModuli.SmoothParameter
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Reduced
import Langlands.AlgebraicGeometry.StratifiedMonodromyConstancy
import StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineFaithful
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Reduction
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.LocallyFreeSite
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.VanishingLocal

/-! # Vanishing on the greatest cameral normalization stratum -/

noncomputable section
universe u v w z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.NormalizationModuli
open Langlands.AlgebraicGeometry.SchemeFiberGeometry (componentCountGeometricPoint)

namespace Langlands.Ngo.Hitchin
namespace DeltaGeneric

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {S Y Z : Scheme.{u}}

private theorem normalization_id (Y : Scheme.{u}) [IsNormal Y] :
    IsCurveNormalization (𝟙 Y) := by
  refine ⟨inferInstance, inferInstance, ⊤, dense_univ, ?_, ?_⟩
  · simp
  · infer_instance

private theorem quotient_zero (ξ : Z ⟶ Y) [IsIso ξ] : IsZero (normalizationQuotient ξ) := by
  have : IsIso (structureToPushforward ξ) := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro U
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso (ξ.app U))
  exact isZero_cokernel_of_epi _

private theorem iso_of_quotient_zero (ξ : Z ⟶ Y) [IsFinite ξ] [IsReduced Y]
    [Surjective ξ] (hz : IsZero (normalizationQuotient ξ)) : IsIso ξ := by
  have : IsSchemeTheoreticallyDominant ξ := IsSchemeTheoreticallyDominant.of_isDominant ξ
  have : Epi (structureToPushforward ξ) := Preadditive.epi_of_isZero_cokernel _ hz
  have := Modules.QuasicoherentLocal.isQuasicoherent_pushforward ξ (SheafOfModules.unit Z.ringCatSheaf)
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _) Y.affineCover).mpr fun i => ?_
  have hU := isAffineOpen_opensRange (Y.affineCover.f i)
  refine ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (morphismRestrictOpensRange ξ (Y.affineCover.f i))).mp
      ((isIso_morphismRestrict_iff_isIso_app ξ hU).mpr ?_)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨ξ.app_injective _,
    Modules.QuasicoherentLocal.surjective_app_of_epi (structureToPushforward ξ) _ hU⟩

/-- Pushforward detects vanishing of the quotient because its support is finite over the base. -/
private theorem iso_of_directImage_zero (y : Y ⟶ S) (ξ : Z ⟶ Y) [IsReduced Y]
    (hy : IsReducedCurveFamily y) (hξ : IsSimultaneousNormalization y ξ)
    (hz : IsZero ((Scheme.Modules.pushforward y).obj (normalizationQuotient ξ))) : IsIso ξ := by
  have : IsFinite ξ := (simultaneousNormalizationFibers S Y Z y ξ hy hξ).1
  have := NormalizationQuotient.surjective y ξ hξ
  have := NormalizationQuotient.support_finite y ξ hy hξ
  let i := (NormalizationQuotient.supportIdeal ξ).subschemeι
  obtain ⟨N, hN, _, ⟨e⟩⟩ := Scheme.Modules.exists_module_on_schemeTheoreticSupport
    (normalizationQuotient ξ)
  have hN' : IsZero ((Scheme.Modules.pushforward (i ≫ y)).obj N) := hz.of_iso
    (((Scheme.Modules.pushforwardComp i y).app N).symm ≪≫ (Scheme.Modules.pushforward y).mapIso e)
  have h0 : IsZero N := by
    rw [IsZero.iff_id_eq_zero]
    exact Stacks.AlgebraicGeometry.ModuleLimits.affinePushforwardFaithful (i ≫ y) hN hN _ _
      (hN'.eq_of_src _ _)
  exact iso_of_quotient_zero ξ (((Scheme.Modules.pushforward i).map_isZero h0).of_iso e.symm)

private theorem subsingleton_sections {M : S.Modules} (h : IsZero M) (U : S.Opens) :
    Subsingleton Γ(M, U) := by
  have hh := congrArg (fun f : M ⟶ M => Scheme.Modules.Hom.app f U) (h.eq_of_src (𝟙 M) 0)
  rw [Scheme.Modules.Hom.zero_app, Scheme.Modules.Hom.id_app] at hh
  have hz (a : Γ(M, U)) : a = 0 := ConcreteCategory.congr_hom hh a
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

private theorem empty_of_free_zero {K : Type u} [Field K] {I : Type u}
    (h : IsZero (SheafOfModules.free (R := (Spec (CommRingCat.of K)).ringCatSheaf) I)) :
    IsEmpty I := by
  let T := Spec (CommRingCat.of K)
  let M : T.Modules := SheafOfModules.unit T.ringCatSheaf
  refine ⟨fun i => ?_⟩
  have hm : IsZero M := by
    rw [IsZero.iff_id_eq_zero]
    have he := Sigma.ι_comp_desc (fun _ : I => 𝟙 M) i
    rw [h.eq_of_tgt (Sigma.ι (fun _ : I => M) i) 0, zero_comp] at he
    exact he.symm
  have : Subsingleton Γ(T, ⊤) := subsingleton_sections hm ⊤
  exact zero_ne_one (Subsingleton.elim (0 : Γ(T, ⊤)) 1)

private theorem zero_of_free_empty (S : Scheme.{u}) (I : Type u) [IsEmpty I] :
    IsZero (SheafOfModules.free (R := S.ringCatSheaf) I) := by
  rw [IsZero.iff_id_eq_zero]
  apply (SheafOfModules.freeHomEquiv _).injective
  funext i
  exact isEmptyElim i

private theorem geometricPoint_apply (s : S)
    (a : Spec (CommRingCat.of (AlgebraicClosure (S.residueField s)))) :
    componentCountGeometricPoint s a = s := by
  unfold componentCountGeometricPoint
  rw [Scheme.Hom.comp_apply]
  exact S.fromSpecResidueField_apply s _

/-- Each trivializing neighborhood meets the open where the geometric fibres vanish. -/
private theorem zero_of_locallyFree [IrreducibleSpace S] (M : S.Modules)
    (hfree : SheafOfModules.IsLocallyFree M)
    (V : S.Opens) (hV : (V : Set S).Nonempty)
    (hz : ∀ s ∈ V, IsZero ((Scheme.Modules.pullback (componentCountGeometricPoint s)).obj M)) :
    IsZero M := by
  obtain ⟨q, hq⟩ := hfree.exists_isLocallyFreeData
  choose i hx he using Stacks.Modules.exists_restrict_iso_free M q hq
  refine Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_of_isZero_restrict_cover
    (fun x => q.X (i x)) (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩) M fun x => ?_
  let U : S.Opens := q.X (i x)
  let I := (q.generators (i x)).I
  obtain ⟨s, hs, hs'⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen ⟨x, hx x⟩ hV
  let t := componentCountGeometricPoint s
  have hr : Set.range t ⊆ Set.range U.ι := by
    rintro _ ⟨a, rfl⟩
    rw [Scheme.Opens.range_ι]
    rw [show t a = s from geometricPoint_apply s a]
    exact hs
  let b := IsOpenImmersion.lift U.ι t hr
  have ht : b ≫ U.ι = t := IsOpenImmersion.lift_fac U.ι t hr
  have h0 := hz s hs'
  change IsZero ((Scheme.Modules.pullback t).obj M) at h0
  rw [← ht] at h0
  have : IsEmpty I := empty_of_free_zero (h0.of_iso
    (((Scheme.Modules.pullbackComp b U.ι).app M).symm ≪≫
      (Scheme.Modules.pullback b).mapIso
        (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm ≪≫ (he x).some) ≪≫
      SheafOfModules.pullbackObjFreeIso b.toRingCatSheafHom I).symm)
  exact (zero_of_free_empty U I).of_iso (he x).some

/-- The direct image of the normalization quotient vanishes on smooth fibres.
Local freeness propagates this vanishing to the whole base. -/
private theorem smooth_of_normalization [IrreducibleSpace S] [IsReduced S]
    (y : Y ⟶ S) (ξ : Z ⟶ Y) (hy : IsReducedCurveFamily y)
    (hξ : IsSimultaneousNormalization y ξ) (V : S.Opens) (hV : (V : Set S).Nonempty)
    (hs : ∀ s ∈ V, Smooth (pullback.snd y (componentCountGeometricPoint s))) :
    Smooth y := by
  have : IsProper y := hy.1.isProper
  have : Flat y := hy.2.1
  have := NormalizationQuotient.geometricallyReduced y ξ hy hξ
  have : Finite (irreducibleComponents S) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  have := GeometricallyReduced.isReduced_of_flat_of_finite_irreducibleComponents y
  obtain ⟨hf, _, hb⟩ := normalizationQuotientDirectImage S Y Z y ξ hy hξ
  have : IsIso ξ := by
    apply iso_of_directImage_zero y ξ hy hξ
    refine zero_of_locallyFree _ hf V hV fun s h => ?_
    let t := componentCountGeometricPoint s
    have : Smooth (pullback.snd y t) := hs s h
    have := stacks_isNoetherian_of_locallyOfFiniteType (pullback.snd y t)
    have := isNormal_of_isRegular _ (isRegular_of_smooth_over_field (pullback.snd y t))
    have hn := (simultaneousNormalizationFibers S Y Z y ξ hy hξ).2.2 _ t
    obtain ⟨e, he, _⟩ := hn.existsUnique_iso (normalization_id _)
    have : IsIso (normalizationBaseChange y ξ t) := by rw [← he]; infer_instance
    obtain ⟨hi, e', _⟩ := hb _ t
    exact ((Scheme.Modules.pushforward (pullback.snd y t)).map_isZero
      (quotient_zero (normalizationBaseChange y ξ t))).of_iso
        (asIso (Modules.DerivedSections.pushforwardBaseChange t y (pullback.snd y t)
          (pullback.fst y t) pullback.condition (normalizationQuotient ξ)) ≪≫
            (Scheme.Modules.pushforward (pullback.snd y t)).mapIso e')
  have : Smooth (ξ ≫ y) := hξ.2.2.2.1
  simpa using (inferInstance : Smooth (inv ξ ≫ (ξ ≫ y)))

variable {A B N X : Scheme.{u}}

/-- The reduction of the inverse image of a stratum still covers that stratum. -/
private theorem stratum_parameter (p : N ⟶ A) (g : B ⟶ A)
    (D : RadicialStratification (pullback.snd p g)) (i : D.strata.Index) :
    ∃ (R : Scheme.{u}) (r : R ⟶ N), IrreducibleSpace R ∧ IsReduced R ∧
      ∀ y, D.strata.label y = i → g y ∈ Set.range (r ≫ p) := by
  let f := pullback.snd p g
  let j := D.inclusion i
  let T := pullback f j
  have : IrreducibleSpace T := StratifiedMonodromy.irreducibleSpace_pullback_inclusion D i
  have h : IsHomeomorph T.nilradical.subschemeι :=
    (universalHomeomorphism_nilradical_subschemeι T).universally_isHomeomorph _ _ _
      IsPullback.of_id_snd
  refine ⟨T.nilradical.subscheme,
    T.nilradical.subschemeι ≫ pullback.fst f j ≫ pullback.fst p g,
    h.homeomorph.symm.surjective.irreducibleSpace h.homeomorph.symm.continuous,
    isReduced_nilradical_subscheme T, fun y hy => ?_⟩
  have hmem : y ∈ Set.range j := by rw [show j = D.inclusion i from rfl, D.range_eq]; exact hy
  obtain ⟨a, rfl⟩ := hmem
  have : Surjective (pullback.snd f j) := D.surjective i
  obtain ⟨b, rfl⟩ := (pullback.snd f j).surjective a
  obtain ⟨c, rfl⟩ := h.surjective b
  refine ⟨c, ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (pullback.fst f j),
    pullback.condition]
  rfl

private theorem smooth_on_top [AlgebraicGeometry.IsNoetherian A]
    (q : Y ⟶ X) (x : X ⟶ A) (hc : IsGenericallyEtaleCurveCover q x)
    (p : N ⟶ A) (g : B ⟶ A)
    (hn : ∀ (R : Scheme.{u}) (r : R ⟶ N), Nonempty (NormalizationFamily (q ≫ x) (r ≫ p)))
    {K : Type u} [Field K] (s : Spec (CommRingCat.of K) ⟶ B)
    (hs : Smooth (pullback.snd (q ≫ x) (s ≫ g)))
    (D : RadicialStratification (pullback.snd p g)) (i : D.strata.Index)
    (hi : IsTop i) (y : B) (hy : D.strata.label y = i) :
    Smooth (pullback.snd (q ≫ x) (componentCountGeometricPoint (g y))) := by
  let f := q ≫ x
  have : IsFinite q := hc.2.2.2.1
  have : Flat q := hc.2.2.2.2.1
  have : IsProper x := hc.1.isProper
  have : Smooth x := hc.2.1
  have : IsProper f := by unfold f; infer_instance
  have : Flat f := by unfold f; infer_instance
  have : LocallyOfFinitePresentation f :=
    FlatEquivalenceRelation.locallyOfFinitePresentation_of_locallyOfFiniteType f
  let V := smoothBaseOpen f
  have hV : ((g ⁻¹ᵁ V) : Set B).Nonempty := by
    obtain ⟨a⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of K)))
    exact ⟨s a, (smoothBaseOpen_iff f (IsPullback.of_hasPullback f (s ≫ g))).mpr hs ⟨a, rfl⟩⟩
  have hd : Dense {b | D.strata.label b = i} := by
    intro b
    rw [D.strata.frontier i]
    exact hi _
  obtain ⟨b, hb, hbi⟩ := dense_iff_inter_open.mp hd _ (g ⁻¹ᵁ V).isOpen hV
  obtain ⟨R, r, _, _, hr⟩ := stratum_parameter p g D i
  obtain ⟨a, ha⟩ := hr b hbi
  let u := r ≫ p
  have hU : ((u ⁻¹ᵁ V) : Set R).Nonempty := by
    refine ⟨a, ?_⟩
    change (r ≫ p) a ∈ V
    rw [ha]
    exact hb
  obtain ⟨M⟩ := hn R r
  have hf : Smooth (pullback.snd f u) := by
    refine smooth_of_normalization _ M.ξ (hc.reducedCurveFamily u) M.normalization _ hU
      fun t ht => ?_
    apply (smoothBaseOpen_iff f ((IsPullback.of_hasPullback (pullback.snd f u)
      (componentCountGeometricPoint t)).paste_horiz (IsPullback.of_hasPullback f u))).mp
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply, geometricPoint_apply]
    exact ht
  apply (smoothBaseOpen_iff f (IsPullback.of_hasPullback f (componentCountGeometricPoint (g y)))).mp
  rintro _ ⟨z, rfl⟩
  rw [geometricPoint_apply]
  exact (smoothBaseOpen_iff f (IsPullback.of_hasPullback f u)).mpr hf (hr y hy)

private theorem smooth_fibre_comp (e : Z ⟶ Y) [Etale e] (f : Y ⟶ A) (a : S ⟶ A)
    (h : Smooth (pullback.snd f a)) : Smooth (pullback.snd (e ≫ f) a) := by
  have sq := (IsPullback.of_hasPullback (e ≫ f) a).flip.of_right'
    (IsPullback.of_hasPullback f a).flip
  have he := MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance
  rw [← (IsPullback.of_hasPullback f a).flip.lift_fst (pullback.snd (e ≫ f) a)
    (pullback.fst (e ≫ f) a ≫ e) (by rw [Category.assoc, pullback.condition])]
  infer_instance

private theorem defect_zero (f : Y ⟶ A) {G : Type v} [Group G] (ρ : G →* Aut (Over.mk f))
    {L : Type w} [AddCommGroup L] (κ : G →* (L ≃ₗ[ℤ] L))
    (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ A)
    (h : Smooth (pullback.snd f a)) :
    fibrewiseNormalizationDefect f ρ κ K a = 0 := by
  have := isNormal_of_isRegular _ (isRegular_of_smooth_over_field (pullback.snd f a))
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨_, 𝟙 (pullback f a), normalization_id _, fibreAction f ρ K a,
    fun g => by simp, ?_⟩
  have : Subsingleton (NormalizationDefectSections (pullback.snd f a) (𝟙 (pullback f a))) :=
    subsingleton_sections (quotient_zero _) ⊤
  exact Module.finrank_zero_of_subsingleton.symm

end DeltaGeneric

open DeltaGeneric

/-- A single smooth cameral fibre on the pointed base forces the defect to vanish
on the greatest stratum of the pointed normalization. -/
theorem deltaVanishesOnTopStratum : DeltaVanishesOnTopStratumStatement.{u,v,w,z} := by
  intro k _ X _ _ hX A _ _ T C π _ _ _ rs _ Wₛ _ _ ρ hπ a x W _ _ D _ _ φ P _ _ F
    L _ _ _ κ _
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let U := regularBase X rs a
  let c := regularParameter X rs a
  let g := forgetToRegular X rs a π x
  have hc := cameralCover_isGenericallyEtaleCurveCover X hX π rs c
    (genericallyRegular_regularParameter X rs a)
  have : AlgebraicGeometry.IsNoetherian A.left := stacks_isNoetherian_of_locallyOfFiniteType A.hom
  have : AlgebraicGeometry.IsNoetherian U.left := by
    change AlgebraicGeometry.IsNoetherian (genericallyRegular X rs a).toScheme
    exact
      { toIsLocallyNoetherian := inferInstance
        toCompactSpace := isCompact_iff_compactSpace.mp
          (TopologicalSpace.NoetherianSpace.isCompact (genericallyRegular X rs a : Set A.left)) }
  dsimp only
  intro E n _ _ h N p M hM S i hi y hy
  obtain ⟨Ω, _, _, s, hs⟩ := h
  have hf := smooth_on_top _ _ hc p g (fun R r => ⟨(hM.1 R r).choose.family⟩)
    s hs S i hi y hy
  apply defect_zero (splitCameralFamily X rs a π P).hom
    (splitCameralFamilyAction X rs a ρ π hπ P F) κ _ (componentCountGeometricPoint (g y))
  change Smooth (pullback.snd
    ((splitCameralFst X P π c ≫ (cameralCover X π c).hom) ≫ projection X U)
      (componentCountGeometricPoint (g y)))
  rw [Category.assoc]
  exact smooth_fibre_comp _ _ _ hf

end Langlands.Ngo.Hitchin
