import Langlands.AbelianScheme.MinimalRegularModel
import Langlands.AlgebraicGeometry.AffineStalkModelNeighbourhood
import Langlands.AlgebraicGeometry.DvrStableNormalization.FlatSurjective
import Langlands.AlgebraicGeometry.SmoothDvrCodimensionOneOpen

/-! # Contraction of a vertical curve and relative minimality -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace Langlands.AbelianScheme

/-- A contraction over the base to a regular proper scheme. The fibre over the
specified closed point has underlying set the image of the curve, and the map
is an isomorphism over the complement of the point. -/
structure VerticalCurveContraction {S X E : Scheme.{u}} (x : X ⟶ S) (j : E ⟶ X) where
  target : Scheme.{u}
  structureMap : target ⟶ S
  contraction : X ⟶ target
  point : target
  closedPoint : IsClosed ({point} : Set target)
  over_base : contraction ≫ structureMap = x
  isRegular : IsRegular target
  isProper : IsProper structureMap
  fibre_eq : contraction ⁻¹' {point} = Set.range j
  isIso_compl : IsIso (contraction ∣_ ⟨{point}ᶜ, closedPoint.isOpen_compl⟩)

private theorem isOpenImmersion_dominant_genericInclusion
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {C X : Scheme.{u}}
    (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X) [Flat x]
    (h : IsPullback i c x (Spec.algebraMap R K)) : IsOpenImmersion i ∧ IsDominant i := by
  let g := Spec.algebraMap R K
  have : IsOpenImmersion g := Langlands.AlgebraicGeometry.isOpenImmersion_spec_fractionRing_of_dvr R K
  have : QuasiCompact g := (quasiCompact_iff_compactSpace g).mpr inferInstance
  have : IsDominant g := Langlands.AlgebraicGeometry.isDominant_specMap_of_injective
    (algebraMap R K) (IsFractionRing.injective R K)
  have : IsSchemeTheoreticallyDominant g := .of_isDominant g
  have : IsSchemeTheoreticallyDominant i := .of_isPullback h.flip
  have : QuasiCompact i := MorphismProperty.of_isPullback (P := @QuasiCompact) h.flip inferInstance
  exact ⟨MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip inferInstance, inferInstance⟩

private theorem isPullback_comp_of_isIso_morphismRestrict
    {C X Y T S : Scheme.{u}} (c : C ⟶ T) (x : X ⟶ S) (y : Y ⟶ S)
    (g : T ⟶ S) [IsOpenImmersion g] (i : C ⟶ X) [IsOpenImmersion i]
    (h : IsPullback i c x g) (b : X ⟶ Y) [Surjective b] (hb : b ≫ y = x)
    (U : Y.Opens) [IsIso (b ∣_ U)] (hU : Set.range (i ≫ b) ⊆ U) :
    IsPullback (i ≫ b) c y g := by
  let W := b ⁻¹ᵁ U
  have hr : Set.range i ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨a, rfl⟩
    exact hU (Set.mem_range_self a)
  let d := IsOpenImmersion.lift W.ι i hr
  have hd : d ≫ W.ι = i := IsOpenImmersion.lift_fac W.ι i hr
  have : IsOpenImmersion (d ≫ W.ι) := hd ▸ inferInstanceAs (IsOpenImmersion i)
  have : IsOpenImmersion d := IsOpenImmersion.of_comp d W.ι
  have hdb : (d ≫ (b ∣_ U)) ≫ U.ι = i ≫ b := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hd]
  have : IsOpenImmersion (i ≫ b) :=
    hdb ▸ inferInstanceAs (IsOpenImmersion ((d ≫ (b ∣_ U)) ≫ U.ι))
  have hri : Set.range i = x ⁻¹' Set.range g := by
    rw [← h.isoPullback_hom_fst]
    change Set.range (pullback.fst x g ∘ h.isoPullback.hom) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr h.isoPullback.hom.surjective, Set.image_univ]
    exact IsOpenImmersion.range_pullbackFst g x
  refine (IsOpenImmersion.isPullback c (i ≫ b) g y ?_ ?_).flip
  · rw [Category.assoc, hb, h.w]
  · ext t
    change y t ∈ Set.range g ↔ t ∈ Set.range (i ≫ b)
    constructor
    · obtain ⟨a, rfl⟩ := b.surjective t
      intro ht
      have ha : x a ∈ Set.range g := by simpa only [← Scheme.Hom.comp_apply, hb] using ht
      obtain ⟨z, rfl⟩ : a ∈ Set.range i := hri.symm ▸ ha
      exact Set.mem_range_self z
    · rintro ⟨z, rfl⟩
      have hz : i z ∈ x ⁻¹' Set.range g := hri ▸ Set.mem_range_self z
      change x (i z) ∈ Set.range g at hz
      simpa only [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply b y, hb] using hz

private theorem generic_and_special_disjoint {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (a : Spec (.of K)) (b : Spec (.of (IsLocalRing.ResidueField R))) :
    Spec.algebraMap R K a ≠ Spec.algebraMap R (IsLocalRing.ResidueField R) b := by
  intro h
  have he := congrArg PrimeSpectrum.asIdeal h
  change a.asIdeal.comap (algebraMap R K) =
    b.asIdeal.comap (IsLocalRing.residue R) at he
  have : a.asIdeal.IsPrime := a.isPrime
  have : b.asIdeal.IsPrime := b.isPrime
  rw [Ideal.eq_bot_of_prime a.asIdeal, Ideal.eq_bot_of_prime b.asIdeal,
    Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K),
    ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue] at he
  exact IsDiscreteValuationRing.not_a_field R he.symm

/-- A contraction of a one-dimensional vertical closed subscheme contradicts
relative minimality. Flatness of the target over the DVR follows from the
schematic density of the identified generic fibre. -/
theorem VerticalCurveContraction.false_of_isMinimalRegularModel
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {C X E : Scheme.{u}}
    {c : C ⟶ Spec (.of K)} {x : X ⟶ Spec (.of R)} {i : C ⟶ X}
    {j : E ⟶ X} [IsClosedImmersion j] (d : VerticalCurveContraction x j)
    (p : E ⟶ Spec (.of (IsLocalRing.ResidueField R)))
    (hvert : p ≫ Spec.algebraMap R (IsLocalRing.ResidueField R) = j ≫ x)
    (hE : topologicalKrullDim E = 1) (hm : IsMinimalRegularModel c x i) : False := by
  let g := Spec.algebraMap R K
  let b := d.contraction
  let y := d.structureMap
  let z := d.point
  let U : d.target.Opens := ⟨{z}ᶜ, d.closedPoint.isOpen_compl⟩
  have : IsIso (b ∣_ U) := d.isIso_compl
  have : IsRegular d.target := d.isRegular
  have : Flat x := hm.1.2.2.1
  have hopen : IsOpenImmersion g :=
    Langlands.AlgebraicGeometry.isOpenImmersion_spec_fractionRing_of_dvr R K
  obtain ⟨hi, hdom⟩ := isOpenImmersion_dominant_genericInclusion c x i hm.1.2.2.2
  have hnt : Nontrivial E := by
    by_contra! h
    let : Subsingleton E := h
    have hdim := topologicalKrullDim_zero_of_discreteTopology E
    rw [hE] at hdim
    exact (not_le_of_gt zero_lt_one) hdim
  have hcollapse (a : E) : b (j a) = z := by
    change j a ∈ b ⁻¹' {z}
    rw [d.fibre_eq]
    exact Set.mem_range_self a
  have : Surjective b := by
    constructor
    intro q
    by_cases hq : q = z
    · obtain ⟨a⟩ : Nonempty E := inferInstance
      exact ⟨j a, (hcollapse a).trans hq.symm⟩
    · obtain ⟨s, hs⟩ := (b ∣_ U).surjective ⟨q, hq⟩
      refine ⟨(b ⁻¹ᵁ U).ι s, ?_⟩
      have hs' := congrArg U.ι hs
      change ((b ∣_ U) ≫ U.ι) s = q at hs'
      rwa [morphismRestrict_ι] at hs'
  have hU : Set.range (i ≫ b) ⊆ U := by
    rintro _ ⟨a, rfl⟩
    change b (i a) ≠ z
    intro ha
    have hmem : i a ∈ d.contraction ⁻¹' {d.point} := ha
    rw [d.fibre_eq] at hmem
    obtain ⟨e, he⟩ := hmem
    have hbase := congrArg (fun f : C ⟶ Spec (.of R) ↦ f a) hm.1.2.2.2.w
    have hclosed := congrArg (fun f : E ⟶ Spec (.of R) ↦ f e) hvert
    change x (i a) = g (c a) at hbase
    change Spec.algebraMap R (IsLocalRing.ResidueField R) (p e) = x (j e) at hclosed
    exact generic_and_special_disjoint (c a) (p e)
      (hbase.symm.trans ((congrArg x he).symm.trans hclosed.symm))
  have hPB := isPullback_comp_of_isIso_morphismRestrict c x y g i hm.1.2.2.2
    b d.over_base U hU
  have : IsOpenImmersion (i ≫ b) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hPB.flip inferInstance
  have : IsDominant (i ≫ b) := inferInstance
  have : QuasiCompact g := (quasiCompact_iff_compactSpace g).mpr inferInstance
  have : QuasiCompact (i ≫ b) := MorphismProperty.of_isPullback (P := @QuasiCompact)
    hPB.flip inferInstance
  have : IsReduced d.target := isReduced_of_isReduced_stalk _
  have : IsSchemeTheoreticallyDominant (i ≫ b) := .of_isDominant _
  let e := FractionRing.algEquiv (A := R) K
  let h := Spec.map (CommRingCat.ofHom e.toRingHom)
  have he : h ≫ Spec.algebraMap R (FractionRing R) = g := by
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map
      (CommRingCat.ofHom (algebraMap R (FractionRing R))) = Spec.map
        (CommRingCat.ofHom (algebraMap R K))
    rw [← Spec.map_comp]
    congr 2
    ext r
    exact e.commutes r
  have hy : Flat y :=
    Langlands.AlgebraicGeometry.DvrStableNormalization.flat_of_injective_generic y (i ≫ b) (c ≫ h)
      (by rw [Category.assoc c h, he]; exact hPB.w)
      (fun V ↦ (i ≫ b).app_injective V.1)
  have hb : IsIso b := hm.2 _ y (i ≫ b) b
    ⟨d.isRegular, d.isProper, hy, hPB⟩ d.over_base rfl
  obtain ⟨a, a', haa'⟩ := exists_pair_ne E
  exact haa' (j.isEmbedding.injective (b.injective ((hcollapse a).trans (hcollapse a').symm)))

end Langlands.AbelianScheme
