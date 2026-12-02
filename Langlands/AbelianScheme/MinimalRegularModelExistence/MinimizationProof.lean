import Langlands.AbelianScheme.MinimalRegularModelExistence.ComponentCount
import Langlands.AbelianScheme.MinimalRegularModelExistence.MinimizationStatement
import Langlands.AlgebraicGeometry.AffineStalkModelNeighbourhood
import Langlands.AlgebraicGeometry.HenselianBirationalSolution.BirationalZMT
import Langlands.AlgebraicGeometry.Picard.DiscreteValuationRingSelfProductLineBundleExtensionProof
import WeilConjectures.AlgebraicGeometry.QuasiFiniteCoordinatesTrait
import WeilConjectures.Topology.DimensionSupremumLocalDimensions

/-! # Minimizing the special-fibre component count -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry.HenselianBirationalSolution

namespace Langlands.AbelianScheme

private theorem nonfinite_fibre_has_specialization {X Y : Scheme.{u}}
    [NoetherianSpace X] (f : X ⟶ Y) (q : Y) (hq : ¬ (f ⁻¹' {q}).Finite) :
    ∃ a b : X, a ⤳ b ∧ a ≠ b ∧ f a = q ∧ f b = q := by
  have : NoetherianSpace (f.fiber q) := (f.fiberι q).isEmbedding.isInducing.noetherianSpace
  obtain ⟨G, hG, _, hcover⟩ :=
    (isClosed_univ : IsClosed (Set.univ : Set (f.fiber q))).exists_finite_forall_exists_specializes
  by_contra hnone
  apply hq
  rw [← f.range_fiberι]
  refine (hG.image (f.fiberι q)).subset ?_
  rintro _ ⟨b, rfl⟩
  obtain ⟨a, ha, hab⟩ := hcover b (Set.mem_univ _)
  refine ⟨a, ha, ?_⟩
  by_contra hab'
  exact hnone ⟨f.fiberι q a, f.fiberι q b, hab.map (f.fiberι q).continuous, hab',
    (f.fiberHomeo q a).2, (f.fiberHomeo q b).2⟩

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem genericPoint_ideal (k : Spec (.of K)) :
    ((Spec.algebraMap R K) k).asIdeal = ⊥ := by
  change k.asIdeal.comap (algebraMap R K) = ⊥
  have : k.asIdeal.IsPrime := k.isPrime
  rw [Ideal.eq_bot_of_prime k.asIdeal]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)

private theorem isOpenImmersion_and_isDominant_of_genericFibre
    {C X : Scheme.{u}} {c : C ⟶ Spec (.of K)} {x : X ⟶ Spec (.of R)} {i : C ⟶ X}
    [Flat x] (h : IsPullback i c x (Spec.algebraMap R K)) :
    IsOpenImmersion i ∧ IsDominant i := by
  let g := Spec.algebraMap R K
  have : IsOpenImmersion g := Langlands.AlgebraicGeometry.isOpenImmersion_spec_fractionRing_of_dvr R K
  have : QuasiCompact g := (quasiCompact_iff_compactSpace g).mpr inferInstance
  have : IsDominant g := Langlands.AlgebraicGeometry.isDominant_specMap_of_injective
    (algebraMap R K)
    (IsFractionRing.injective R K)
  have : IsSchemeTheoreticallyDominant g := .of_isDominant _
  have : IsSchemeTheoreticallyDominant i := .of_isPullback h.flip
  have : QuasiCompact i := MorphismProperty.of_isPullback (P := @QuasiCompact) h.flip inferInstance
  exact ⟨MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip inferInstance, inferInstance⟩

private theorem fibre_dimension_le_one
    {C X : Scheme.{u}} {c : C ⟶ Spec (.of K)} (x : X ⟶ Spec (.of R)) {i : C ⟶ X}
    [Flat x] [LocallyOfFiniteType x] [SmoothOfRelativeDimension 1 c]
    (h : IsPullback i c x (Spec.algebraMap R K)) (s : Spec (.of R)) :
    topologicalKrullDim (x.fiber s) ≤ 1 := by
  let g := Spec.algebraMap R K
  have : IsOpenImmersion g := Langlands.AlgebraicGeometry.isOpenImmersion_spec_fractionRing_of_dvr R K
  let k : Spec (.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  have hη (t : Spec (.of R)) : g k ⤳ t := by
    apply (PrimeSpectrum.le_iff_specializes (g k) t).mp
    change (g k).asIdeal ≤ t.asIdeal
    rw [genericPoint_ideal k]
    exact bot_le
  have hd : topologicalKrullDim (pullback x g : Scheme.{u}) ≤ 1 := by
    rw [← IsHomeomorph.topologicalKrullDim_eq _ h.isoPullback.hom.homeomorph.isHomeomorph]
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension c 1
  rw [topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  refine iSup_le fun a ↦ ?_
  generalize ha : x.fiberι s a = b
  have hbs : x b = s := by rw [← ha]; exact (x.fiberHomeo s a).2
  subst s
  have hae : a = x.asFiber b := (x.fiberι _).isEmbedding.injective
    (ha.trans (x.fiberι_asFiber _).symm)
  rw [hae]
  exact (topologicalKrullDimAt_asFiber_le_topologicalKrullDim_pullback
    x b g k (hη (x b))).trans hd

private theorem specialFibre_count_lt
    {C X Y : Scheme.{u}} {c : C ⟶ Spec (.of K)}
    {x : X ⟶ Spec (.of R)} {y : Y ⟶ Spec (.of R)} {i : C ⟶ X} {j : C ⟶ Y}
    [SmoothOfRelativeDimension 1 c]
    (hX : IsRegularProperModel c x i) (hY : IsRegularProperModel c y j)
    (f : X ⟶ Y) (hf : f ≫ y = x) (hi : i ≫ f = j) (hniso : ¬ IsIso f) :
    nontrivialComponentCount (y.fiber (IsLocalRing.closedPoint R)) <
      nontrivialComponentCount (x.fiber (IsLocalRing.closedPoint R)) := by
  classical
  obtain ⟨hRX, hPx, hFx, hGX⟩ := hX
  obtain ⟨hRY, hPy, hFy, hGY⟩ := hY
  obtain ⟨hiOpen, hiDom⟩ := isOpenImmersion_and_isDominant_of_genericFibre hGX
  obtain ⟨hjOpen, hjDom⟩ := isOpenImmersion_and_isDominant_of_genericFibre hGY
  have : IsProper (f ≫ y) := hf.symm ▸ hPx
  have : IsProper f := IsProper.of_comp f y
  have : IsDominant (i ≫ f) := by simpa only [hi] using hjDom
  have : IsDominant f := IsDominant.of_comp i f
  have : Surjective f := surjective_of_isDominant_of_isClosed_range f
    (by rw [← Set.image_univ]; exact f.isClosedMap _ isClosed_univ)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian y
  have : CompactSpace X := (quasiCompact_iff_compactSpace x).mp inferInstance
  have : CompactSpace Y := (quasiCompact_iff_compactSpace y).mp inferInstance
  have : IsNoetherian X := ⟨⟩
  have : IsNoetherian Y := ⟨⟩
  obtain ⟨q, hq⟩ : ∃ q : Y, ¬ (f ⁻¹' {q}).Finite := by
    by_contra! hfin
    apply hniso
    have : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton _ hfin
    have : IsReduced X := isReduced_of_isReduced_stalk X
    have : IsOpenImmersion (i.opensRange.ι ≫ f) := by
      rw [← i.isoOpensRange_inv_comp, Category.assoc, hi]
      infer_instance
    have hOpen : IsOpenImmersion f := isOpenImmersion_of_birational f
      (fun z ↦ ⟨inferInstance, IsRegular.isIntegrallyClosed_stalk z⟩) i.opensRange hiDom.denseRange
    exact (isIso_iff_isOpenImmersion_and_surjective f).mpr ⟨hOpen, inferInstance⟩
  obtain ⟨a, b, hab, hne, haq, hbq⟩ := nonfinite_fibre_has_specialization f q hq
  have ha0 : x a = y q := by rw [← hf, Scheme.Hom.comp_apply, haq]
  have hb0 : x b = y q := by rw [← hf, Scheme.Hom.comp_apply, hbq]
  let g := Spec.algebraMap R K
  let s : Spec (.of R) := IsLocalRing.closedPoint R
  have hqclosed : y q = s := by
    refine PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal ((y q).isPrime.isMaximal ?_))
    intro hbot
    let k : Spec (.of K) := ⟨⊥, Ideal.isPrime_bot⟩
    have hqgen : y q = g k := PrimeSpectrum.ext (hbot.trans (genericPoint_ideal k).symm)
    have liftGenericPoint (t : X) (ht : x t = g k) : t ∈ Set.range i := by
      obtain ⟨p, hp, _⟩ := Scheme.Pullback.exists_preimage_pullback t k ht
      refine ⟨hGX.isoPullback.inv p, ?_⟩
      change (hGX.isoPullback.inv ≫ i) p = _
      rwa [hGX.isoPullback_inv_fst]
    obtain ⟨a', rfl⟩ := liftGenericPoint a (ha0.trans hqgen)
    obtain ⟨b', rfl⟩ := liftGenericPoint b (hb0.trans hqgen)
    apply hne
    congr 1
    apply j.isOpenEmbedding.injective
    rw [← hi, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, haq, hbq]
  let F : x.fiber s ⟶ y.fiber s :=
    pullback.lift (x.fiberι s ≫ f) (x.fiberToSpecResidueField s)
      (by rw [Category.assoc, hf, x.fiber_fac])
  have hF : F ≫ y.fiberι s = x.fiberι s ≫ f := pullback.lift_fst _ _ _
  have hF' : F ≫ y.fiberToSpecResidueField s = x.fiberToSpecResidueField s :=
    pullback.lift_snd _ _ _
  have hFpb : IsPullback F (x.fiberι s) (y.fiberι s) f := by
    refine IsPullback.of_right ?_ hF (IsPullback.of_hasPullback y _).flip
    change IsPullback (F ≫ y.fiberToSpecResidueField s) (x.fiberι s) _ (f ≫ y)
    rw [hF', hf]
    exact (IsPullback.of_hasPullback x ((Spec (.of R)).fromSpecResidueField s)).flip
  have : IsProper F := MorphismProperty.of_isPullback (P := @IsProper) hFpb.flip inferInstance
  have hFsurj : Surjective F :=
    MorphismProperty.of_isPullback (P := @Surjective) hFpb.flip inferInstance
  have : NoetherianSpace (x.fiber s) := (x.fiberι s).isEmbedding.isInducing.noetherianSpace
  have : NoetherianSpace (y.fiber s) := (y.fiberι s).isEmbedding.isInducing.noetherianSpace
  let A := (x.fiberHomeo s).symm ⟨a, ha0.trans hqclosed⟩
  let B := (x.fiberHomeo s).symm ⟨b, hb0.trans hqclosed⟩
  have hA : x.fiberι s A = a := x.fiberι_fiberHomeo_symm _ _
  have hB : x.fiberι s B = b := x.fiberι_fiberHomeo_symm _ _
  have hAB : A ⤳ B :=
    (x.fiberι s).isEmbedding.isInducing.specializes_iff.mp (by rwa [hA, hB])
  have hABne : A ≠ B := fun h ↦ hne (hA.symm.trans ((congrArg (x.fiberι s) h).trans hB))
  have hFAB : F A = F B := by
    apply (y.fiberι s).isEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hF,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hA, hB, haq, hbq]
  exact nontrivialComponentCount_lt_of_specializes F.continuous F.isClosedMap F.surjective
    (fibre_dimension_le_one x hGX s) hAB hABne hFAB

/-- Among the regular proper models receiving a morphism of models from the given model,
choose one with the fewest special-fibre components containing two distinct points. -/
theorem minimalRegularModelOfRegularModel : MinimalRegularModelOfRegularModelStatement.{u} := by
  classical
  intro R K _ _ _ _ _ _ C X c x i hc hX
  have := hc.1
  let count {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :=
    nontrivialComponentCount (t.fiber (IsLocalRing.closedPoint R))
  let reaches (n : ℕ) :=
    ∃ (Y : Scheme.{u}) (y : Y ⟶ Spec (.of R)) (j : C ⟶ Y),
      IsRegularProperModel c y j ∧
        ∃ f : X ⟶ Y, f ≫ y = x ∧ i ≫ f = j ∧ count y = n
  have h : ∃ n, reaches n := ⟨count x, X, x, i, hX, 𝟙 X, by simp, by simp, rfl⟩
  obtain ⟨Y, y, j, hY, f, hf, hi, hcount⟩ := Nat.find_spec h
  refine ⟨Y, y, j, ⟨hY, ?_⟩, f, hf, hi⟩
  intro Z z k m hZ hm hk
  by_contra hniso
  have hlt : count z < count y := specialFibre_count_lt hY hZ m hm hk hniso
  exact Nat.find_min h (hlt.trans_eq hcount)
    ⟨Z, z, k, hZ, f ≫ m, by rw [Category.assoc, hm, hf], by rw [← Category.assoc, hi, hk], rfl⟩

end Langlands.AbelianScheme
