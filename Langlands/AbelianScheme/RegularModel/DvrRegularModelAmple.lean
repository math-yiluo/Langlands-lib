import Langlands.AbelianScheme.RegularModel.HorizontalCartier
import Langlands.AbelianScheme.RegularModel.CurveCartierAmple
import Langlands.AbelianScheme.RegularModel.ModelAmpleSpreading
import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.MinimalRegularModel
import Langlands.AlgebraicGeometry.FlatModelDimension
import Langlands.AlgebraicGeometry.AffineStalkModelNeighbourhood
import Langlands.AlgebraicGeometry.Picard.DvrAbelianGeometry
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericPointCoheight
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.RestrictOpen
import WeilConjectures.AlgebraicGeometry.Ample.AmpleOnReductionNoetherian
import WeilConjectures.AlgebraicGeometry.EffectiveCartierSum
import WeilConjectures.AlgebraicGeometry.TensorPullbackAdjunction
import StacksFrontier.Topology.Sober.Generization

/-! # Very ample bundles on regular proper models over a discrete valuation ring -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace Order
open CategoryTheory.Limits hiding pullback
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

/-- The tensor pullback and the inverse-image pullback of modules agree, both being left
adjoint to the pushforward. -/
private noncomputable def tensorPullbackIsoPullback {A B : Scheme.{u}} (a : A ⟶ B) :
    AlgebraicGeometry.Scheme.Modules.tensorPullback a ≅
      AlgebraicGeometry.Scheme.Modules.pullback a :=
  (Classical.choice
    (AlgebraicGeometry.Scheme.Modules.nonempty_tensorPullbackAdjunction a)).leftAdjointUniq
    (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction a)

open Scheme.Modules Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard.PrimeDivisor

attribute [-instance] AlgebraicGeometry.Scheme.Modules.monoidalCategory
  AlgebraicGeometry.Scheme.Modules.symmetricCategory AlgebraicGeometry.Scheme.Modules.monoidalClosed
  Langlands.Scheme.Modules.tensorMonoidalCategory Langlands.Scheme.Modules.tensorSymmetricCategory

private theorem isInvertible_mul {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hI : I.IsInvertible) (hJ : J.IsInvertible) : (I * J).IsInvertible := by
  intro x
  obtain ⟨W, hxW, -, ⟨r, hr, hR⟩, ⟨s, hs, hS⟩⟩ :=
    Scheme.IdealSheafData.exists_affineOpens_isRegularPrincipal hI hJ (O := ⊤) (Opens.mem_top x)
  refine ⟨W, hxW, r * s, mul_mem hr hs, ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hR, hS, Ideal.span_singleton_mul_span_singleton]

private theorem isInvertible_of_avoids_genericPoints {Y : Scheme.{u}} [IsReduced Y]
    (D : Y.IdealSheafData) (hD : D.IsLocallyPrincipal)
    (hη : ∀ a ∈ genericPoints Y, a ∉ (D.support : Set Y)) : D.IsInvertible := by
  intro y
  obtain ⟨U, hy, ⟨f, hf⟩⟩ := hD y
  have hUa : IsAffineOpen U.1 := U.2
  have hnon (P : Ideal Γ(Y, U.1)) (hP : P ∈ minimalPrimes Γ(Y, U.1)) : f ∉ P := by
    intro hfP
    let p : Spec Γ(Y, U.1) := ⟨P, hP.1.1⟩
    have hp : p ∈ genericPoints (Spec Γ(Y, U.1)) := PrimeSpectrum.mem_genericPoints_iff.mpr hP
    have hgen : hUa.fromSpec p ∈ genericPoints Y := by
      rw [TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq] at hp ⊢
      intro y hy
      obtain ⟨p', rfl⟩ : y ∈ Set.range hUa.fromSpec :=
        hUa.fromSpec.isOpenEmbedding.isOpen_range.stableUnderGeneralization hy ⟨p, rfl⟩
      rw [hp p' (hUa.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp hy)]
    have hpU : hUa.fromSpec p ∈ (U.1 : Set Y) := hUa.range_fromSpec ▸ Set.mem_range_self p
    apply hη _ hgen
    rw [SetLike.mem_coe, D.mem_support_iff_of_mem (U := U) hpU, Scheme.mem_zeroLocus_iff]
    intro g hg hpg
    have hg' : g ∈ P := by
      rw [hf] at hg
      exact (Ideal.span_singleton_le_iff_mem P).mpr hfP hg
    have hpg' : p ∈ PrimeSpectrum.basicOpen g := by
      rw [← hUa.fromSpec_preimage_basicOpen g]
      exact hpg
    exact (PrimeSpectrum.mem_basicOpen g p).mp hpg' hg'
  refine ⟨U, hy, f, ?_, hf⟩
  refine mem_nonZeroDivisors_iff_left.mpr fun r hr ↦ ?_
  rw [← Ideal.mem_bot, ← Ideal.radical_bot_of_isReduced, ← Ideal.sInf_minimalPrimes]
  exact Ideal.mem_sInf.mpr fun P hP ↦ (hP.1.1.mem_or_mem
    (show f * r ∈ P from hr ▸ P.zero_mem)).resolve_left (hnon P hP)

private theorem finite_support_of_avoids_genericPoints {Y : Scheme.{u}} [IsNoetherian Y]
    (D : Y.IdealSheafData) (hdim : topologicalKrullDim Y ≤ 1)
    (hη : ∀ a ∈ genericPoints Y, a ∉ (D.support : Set Y)) : (D.support : Set Y).Finite := by
  have h (C : Set Y) (hC : C ∈ irreducibleComponents Y) : ((D.support : Set Y) ∩ C).Finite := by
    have hc := isClosed_of_mem_irreducibleComponents C hC
    let : IrreducibleSpace C := Subtype.irreducibleSpace hC.1
    let : QuasiSober C := hc.isClosedEmbedding_subtypeVal.quasiSober
    let a := (genericPoints.ofComponent ⟨C, hC⟩).1
    have ha := genericPoints.isGenericPoint_ofComponent ⟨C, hC⟩
    let W : Set C := Subtype.val ⁻¹' (D.support : Set Y)ᶜ
    have hW : IsOpen W := D.support.isClosed.isOpen_compl.preimage continuous_subtype_val
    have hWne : W.Nonempty := ⟨⟨a, ha.mem⟩, hη a (genericPoints.ofComponent ⟨C, hC⟩).2⟩
    have hdimC : topologicalKrullDim C ≤ 1 :=
      Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans hdim
    refine ((hW.finite_compl_of_topologicalKrullDim_le_one hdimC hWne).image
      (Subtype.val : C → Y)).subset ?_
    rintro x ⟨hx, hxC⟩
    exact ⟨⟨x, hxC⟩, not_not.mpr hx, rfl⟩
  refine (finite_irreducibleComponents_of_isNoetherian.biUnion h).subset fun x hx ↦ ?_
  exact Set.mem_iUnion₂.mpr ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x,
    hx, mem_irreducibleComponent⟩

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {C X : Scheme.{u}} {c : C ⟶ Spec (.of K)} {x : X ⟶ Spec (.of R)} {i : C ⟶ X}

omit [IsDiscreteValuationRing R] in
/-- The irreducible generic curve is dense in the regular model. -/
theorem isIntegral_of_regularProperCurveModel (hc : IsSmoothProperCurve c)
    (hX : IsRegularProperModel c x i) : IsIntegral X := by
  have := hc.1
  have := hc.2.1
  have := hc.2.2
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsRegular C := IsRegular.of_smooth c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton c
  have : IrreducibleSpace C := IsRegular.irreducibleSpace C
  have := hX.1
  have := hX.2.2.1
  let g := Spec.algebraMap R K
  have : IsDominant g := isDominant_specMap_of_injective (algebraMap R K) (IsFractionRing.injective R K)
  have : IsSchemeTheoreticallyDominant g := .of_isDominant g
  have : QuasiCompact g := (quasiCompact_iff_compactSpace g).mpr inferInstance
  have : IsSchemeTheoreticallyDominant i := .of_isPullback hX.2.2.2.flip
  have : QuasiCompact i :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hX.2.2.2.flip inferInstance
  have hd : DenseRange i := (isDominant_iff _).1 inferInstance
  have : IrreducibleSpace X := (irreducibleSpace_def X).mpr (by
    rw [Set.top_eq_univ, ← hd.closure_range]
    have h := (IrreducibleSpace.isIrreducible_univ C).image i i.continuous.continuousOn
    rw [Set.image_univ] at h
    exact h.closure)
  have := isReduced_of_isReduced_stalk X
  exact isIntegral_of_irreducibleSpace_of_isReduced X

/-- A regular proper model of a smooth proper geometrically connected curve
over a discrete valuation ring admits a relatively very ample line bundle. -/
theorem exists_veryAmple_regularProperCurveModel (hc : IsSmoothProperCurve c)
    (hX : IsRegularProperModel c x i) : ∃ A : X.Modules, IsVeryAmple x A := by
  classical
  have := hc.1
  have := hc.2.2
  have : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton c
  have := hX.1
  have := hX.2.1
  have := hX.2.2.1
  have : IsIntegral X := isIntegral_of_regularProperCurveModel hc hX
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType x
  let R₀ : Spec (.of R) := IsLocalRing.closedPoint R
  let F := x.fiber R₀
  let Y := F.nilradical.subscheme
  let e := F.nilradical.subschemeι
  let f := x.fiberι R₀
  let u := e ≫ f
  have : IsPreimmersion u := @IsPreimmersion.comp _ _ _ e f
    (inferInstanceAs (IsPreimmersion F.nilradical.subschemeι))
    (inferInstanceAs (IsPreimmersion (x.fiberι R₀)))
  let p : Y ⟶ Spec (.of ((Spec (.of R)).residueField R₀)) := e ≫ x.fiberToSpecResidueField R₀
  have : LocallyOfFiniteType (x.fiberToSpecResidueField R₀) := by
    set_option backward.isDefEq.respectTransparency.types false in
    exact MorphismProperty.pullback_snd _ _ (inferInstanceAs (LocallyOfFiniteType x))
  have : IsProper (x.fiberToSpecResidueField R₀) := by
    set_option backward.isDefEq.respectTransparency.types false in
    exact MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsProper x))
  have : IsNoetherian (Spec ((Spec (.of R)).residueField R₀)) := by
    set_option backward.isDefEq.respectTransparency.types false in infer_instance
  have : IsNoetherian F :=
    isNoetherian_of_locallyOfFiniteType (x.fiberToSpecResidueField R₀)
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType e
  have : IsProper p := inferInstanceAs (IsProper (e ≫ x.fiberToSpecResidueField R₀))
  have he : IsHomeomorph e := isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨e.isEmbedding, by rw [← Set.range_eq_univ, F.nilradical.range_subschemeι, F.support_nilradical]; rfl⟩
  let g := Spec.algebraMap R K
  have : IsOpenImmersion g := isOpenImmersion_spec_fractionRing_of_dvr R K
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hX.2.2.2.flip inferInstance
  obtain ⟨a, ha⟩ : genericPoint X ∈ Set.range i :=
    ((genericPoint_spec X).mem_open_set_iff i.isOpenEmbedding.isOpen_range).mpr
      ⟨_, trivial, Classical.arbitrary C, rfl⟩
  have hgen : x (genericPoint X) = g (c a) := by
    rw [← ha]
    exact congrArg (fun h : C ⟶ Spec (.of R) ↦ h a) hX.2.2.2.w
  have : LocallyOfFinitePresentation x := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hdimF : topologicalKrullDim F ≤ 1 := by
    refine (topologicalKrullDim_fiber_le_genericPoint x R₀).trans ?_
    rw [hgen, ← (specifiedFibreHomeomorph hX.2.2.2 (c a)).isHomeomorph.topologicalKrullDim_eq]
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension c 1
  have hdimY : topologicalKrullDim Y ≤ 1 := he.isInducing.topologicalKrullDim_le.trans hdimF
  have hco (a : Y) (ha : a ∈ genericPoints Y) : coheight (u a) = 1 := by
    have hgenF : e a ∈ genericPoints F := by
      rw [TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq] at ha ⊢
      intro y hy
      obtain ⟨b, rfl⟩ := he.surjective y
      rw [ha b (he.isEmbedding.isInducing.specializes_iff.mp hy)]
    exact coheight_fiberι_eq_one_of_isDedekindDomain x (IsDiscreteValuationRing.not_a_field R) hgenF
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let r := x.appTop (Picard.DvrAbelianGeometry.unif π)
  have hrw (a : X) : a ∈ X.basicOpen r ↔ x a ≠ R₀ := by
    change a ∈ X.basicOpen (x.appTop (Picard.DvrAbelianGeometry.unif π)) ↔ _
    rw [← Scheme.preimage_basicOpen_top]
    exact Picard.DvrAbelianGeometry.mem_basicOpen_unif_iff hπ _
  have hvertical (a : Y) : x (u a) = R₀ := (x.fiberHomeo R₀ (e a)).2
  have hη : x (genericPoint X) ≠ R₀ := by
    rw [hgen]
    have h : g (c a) = (⟨⊥, inferInstance⟩ : PrimeSpectrum R) := by
      apply PrimeSpectrum.ext
      change (c a).asIdeal.comap (algebraMap R K) = ⊥
      have : (c a).asIdeal.IsPrime := (c a).isPrime
      rw [Ideal.eq_bot_of_prime (c a).asIdeal,
        Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)]
    rw [h]
    exact Picard.DvrAbelianGeometry.bot_ne_closedPoint
  have hr : r ≠ 0 := by
    intro h
    have h' := (hrw (genericPoint X)).mpr hη
    simp [h] at h'
  have hdiv (T : Set Y) (hT : T ∈ irreducibleComponents Y) (hnt : ¬ T.Subsingleton) :
      ∃ I : X.IdealSheafData, I.IsInvertible ∧
        (∀ b ∈ genericPoints Y, u b ∉ (I.support : Set X)) ∧ ∃ a ∈ T, u a ∈ (I.support : Set X) := by
    let b := (genericPoints.ofComponent ⟨T, hT⟩).1
    have hb := genericPoints.isGenericPoint_ofComponent ⟨T, hT⟩
    have hbg := (genericPoints.ofComponent ⟨T, hT⟩).2
    obtain ⟨a, ha, hab⟩ : ∃ a ∈ T, a ≠ b := by
      by_contra! h
      exact hnt fun a ha a' ha' ↦ (h a ha).trans (h a' ha').symm
    have hba := hb.specializes ha
    let := specializationOrder X
    have hlt : u a < u b := lt_of_le_of_ne (show u a ≤ u b from hba.map u.continuous)
      (fun h ↦ hab (u.isEmbedding.injective h))
    have hdim : 2 ≤ ringKrullDim (X.presheaf.stalk (u a)) := by
      rw [ringKrullDim_stalk_eq_coheight]
      have h1 := coheight_add_one_le hlt
      rw [hco b hbg, one_add_one_eq_two] at h1
      exact (WithBot.coe_le_coe.mpr h1 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ _)
    obtain ⟨z, hza, hz, hzc, hC⟩ := exists_cartier_generization_in_basicOpen (u a) hdim hr
    refine ⟨closureIdeal z, hC, ?_, ⟨a, ha, ?_⟩⟩
    · intro w hw hmem
      have hs : z ⤳ u w := specializes_iff_mem_closure.mpr (by simpa [closureIdeal] using hmem)
      have hn : z ≠ u w := fun h ↦ (hrw z).mp hz (h ▸ hvertical w)
      have h := coheight_add_one_le (lt_of_le_of_ne (show u w ≤ z from hs) (fun h ↦ hn h.symm))
      rw [hzc, hco w hw] at h
      exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) h
    · simpa [closureIdeal] using specializes_iff_mem_closure.mp hza
  have hall (B : Finset (Set Y)) (hB : ↑B ⊆ irreducibleComponents Y) :
      ∃ I : X.IdealSheafData, I.IsInvertible ∧
        (∀ b ∈ genericPoints Y, u b ∉ (I.support : Set X)) ∧
        ∀ T ∈ B, T.Subsingleton ∨ ∃ a ∈ T, u a ∈ (I.support : Set X) := by
    induction B using Finset.induction_on with
    | empty =>
      refine ⟨⊤, ?_, by simp, by simp⟩
      intro y
      obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
      exact ⟨⟨U, hU⟩, hy, 1, one_mem _, by simp⟩
    | insert T B hTB ih =>
      obtain ⟨I, hI, hηI, hBI⟩ := ih (fun U hU ↦ hB (Finset.mem_insert_of_mem hU))
      by_cases hT : T.Subsingleton
      · exact ⟨I, hI, hηI, fun U hU ↦ (Finset.mem_insert.mp hU).elim
          (fun h ↦ Or.inl (h ▸ hT)) (hBI U)⟩
      obtain ⟨J, hJ, hηJ, a, ha, haJ⟩ := hdiv T (hB (Finset.mem_insert_self _ _)) hT
      refine ⟨I * J, isInvertible_mul hI hJ, ?_, ?_⟩
      · intro w hw
        rw [Scheme.IdealSheafData.support_mul]
        exact fun h ↦ h.elim (hηI w hw) (hηJ w hw)
      · intro U hU
        rcases Finset.mem_insert.mp hU with rfl | hU
        · exact Or.inr ⟨a, ha, Scheme.IdealSheafData.support_mul I J ▸ Or.inr haJ⟩
        · rcases hBI U hU with hS | ⟨b, hb, hbI⟩
          · exact Or.inl hS
          · exact Or.inr ⟨b, hb, Scheme.IdealSheafData.support_mul I J ▸ Or.inl hbI⟩
  let hfin := finite_irreducibleComponents_of_isNoetherian (X := Y)
  obtain ⟨J, hJ, hηJ, hmeet⟩ := hall hfin.toFinset (by simp [Set.Finite.coe_toFinset])
  let D := J.comap u
  have hηD (a : Y) (ha : a ∈ genericPoints Y) : a ∉ (D.support : Set Y) := by
    simpa [D, Scheme.IdealSheafData.support_comap] using hηJ a ha
  have hD := isInvertible_of_avoids_genericPoints D (hJ.isLocallyPrincipal.comap u) hηD
  let : Finite D.subscheme := by
    have hfin := finite_support_of_avoids_genericPoints D hdimY hηD
    let := hfin.to_subtype
    exact Finite.of_injective (fun a ↦ (⟨D.subschemeι a,
      (show D.subschemeι a ∈ (D.support : Set Y) from
        D.range_subschemeι ▸ Set.mem_range_self a)⟩ : D.support))
      (fun _ _ h ↦ D.subschemeι.isEmbedding.injective (congrArg Subtype.val h))
  have : IsFinite (D.subschemeι ≫ p) := IsFinite.of_finite_of_locallyOfFiniteType _
  have hampD := isAmple_dual_toModules_of_meets_curveComponents p hdimY D hD fun T hT ↦ by
    rcases hmeet T (hfin.mem_toFinset.mpr hT) with hs | ⟨a, ha, haJ⟩
    · exact Or.inl hs
    · let b := genericPoints.ofComponent ⟨T, hT⟩
      exact Or.inr ⟨a, ha, b.1, (genericPoints.isGenericPoint_ofComponent ⟨T, hT⟩).mem,
        by simpa [D, Scheme.IdealSheafData.support_comap] using haJ, hηD b.1 b.2⟩
  have := hJ.isInvertible_dual_toModules
  let L := J.toModulesᵛ
  let N := (pullback f).obj L
  obtain ⟨s, hs⟩ := hJ.exists_zeroLocus_eq
  have := AlgebraicGeometry.Scheme.Modules.IsInvertible.sheafOfModules_isInvertible (𝟙_ X.Modules)
  have := AlgebraicGeometry.Scheme.Modules.IsInvertible.sheafOfModules_isInvertible L
  have := AlgebraicGeometry.Scheme.Modules.IsInvertible.sheafOfModules_isInvertible (𝟙_ Y.Modules)
  have := AlgebraicGeometry.Scheme.Modules.IsInvertible.sheafOfModules_isInvertible
    ((pullback u).obj L)
  let σ : 𝟙_ Y.Modules ⟶ (pullback u).obj L := (pullbackObjUnitIso u).inv ≫ (pullback u).map s
  have hσ : σ.zeroLocus = D := by
    rw [Hom.zeroLocus_eq_of_arrowIso σ ((pullback u).map s)
      (Arrow.isoMk (pullbackObjUnitIso u).symm (Iso.refl _) (by simp [σ]))]
    rw [← Hom.comap_zeroLocus, hs]
  obtain ⟨eD⟩ := σ.nonempty_iso_dual_toModules_tensorObj (hσ.symm ▸ hD)
  let ep : tensorPullback e ≅ pullback e := tensorPullbackIsoPullback e
  have := hD.isInvertible_dual_toModules
  let eN : (tensorPullback e).obj N ≅ D.toModulesᵛ :=
    ep.app N ≪≫ (pullbackComp e f).app L ≪≫ eD ≪≫
      ρ_ _ ≪≫ eqToIso (congrArg (fun I : Y.IdealSheafData ↦ I.toModulesᵛ) hσ)
  have : ((tensorPullback e).obj N).IsInvertible := ((invertible_pullback_tensor e).1 N).2
  have hampF := (isAmple_iff_of_isClosedImmersion_of_isHomeomorph e he N).mp
    ((isAmple_iff_of_iso eN).mpr hampD)
  exact exists_isVeryAmple_of_moduleIsAmple x L (moduleIsAmple_of_closedFibre x L hampF)

end Langlands.AbelianScheme
