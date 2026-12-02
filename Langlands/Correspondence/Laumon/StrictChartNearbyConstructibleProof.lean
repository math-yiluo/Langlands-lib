import Langlands.Correspondence.Laumon.StrictTraitCompletion
import Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionStatement
import Langlands.Correspondence.Laumon.NearbyGenericFibreProof
import Langlands.Correspondence.Laumon.VanishingCyclesTraitChangeProof
import WeilConjectures.SixFunctors.NearbyCycles.TraitChangeFiniteCoefficient
import WeilConjectures.TraceFormula.Specialization.NearbyFinitenessTorsionModels
import WeilConjectures.TraceFormula.Specialization.TraitModelRestrict
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleOpenCover
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.BoundedConstructibleFinite
import WeilConjectures.SixFunctors.Etale.Derived.SepClosedCohomology

/-!
# Bounded constructibility of the nearby cycles of strict charts: proof

The theorem `strictChartNearbyConstructible` proves `StrictChartNearbyConstructibleStatement`,
Deligne's finiteness theorem for the nearby cycles of a strict chart with finite coefficients
(SGA 4½, *Th. finitude*, Théorème 3.2). The strict target trait `R^nr = endStrictRing k` is not
a power series ring, while the finiteness theorem of weil-conjectures
(`NearbyCyclesModel.preservesBoundedConstructible_of_isTraitModel_of_finite`) is about models
over `Spec κ⟦t⟧`. The proof changes the trait along the embedding
`ι' = strictTraitCompletion k : R^nr ⟶ κ⟦t⟧`, with the invariance of nearby cycles under change
of strictly henselian trait (SGA 4½, *Th. finitude*, Proposition 3.7). The version used is
`isIso_pullbackExchange_app_of_isPullback_trait_finite` of weil-conjectures, which additionally
assumes that the maximal ideal of the source trait generates that of the target.

## Main results

- `boundedConstructible_geometricNearbyCycles_of_traitEmbedding`: for a model of finite type
  with separated total space over a strictly henselian discrete valuation ring `R₁` with an
  injective, local and unramified embedding into `κ⟦t⟧`, whose special fibre is the fibre over
  the closed point of `Spec κ⟦t⟧`, the geometric nearby cycles preserve bounded constructible
  complexes.
- `isPullback_strictChartSpecialConstants`: the special fibre of the strict chart `X^nr` is its
  fibre over the closed point `Spec κ` of `Spec κ⟦t⟧`.
- `boundedConstructible_algebraicTraitNearbyCycles`: the nearby cycles of the model
  `algebraicTraitNearbyModel ι f` preserve bounded constructible complexes; the proof covers
  `X^nr` by finitely many affine opens.
- `strictChartNearbyConstructible : StrictChartNearbyConstructibleStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section General

/-- A quasi-compact scheme is covered by finitely many affine opens. -/
theorem exists_affineOpens_cover_of_compactSpace (Y : Scheme.{u}) [CompactSpace Y] :
    ∃ (n : ℕ) (V : Fin n → Y.affineOpens), ∀ x, ∃ a, x ∈ (V a : Y.Opens) := by
  obtain ⟨s, hs, hs'⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens (X := Y)
    (U := ⊤)).1 isCompact_univ
  have := hs.fintype
  refine ⟨Fintype.card s, fun a ↦ ((Fintype.equivFin s).symm a).1, fun x ↦ ?_⟩
  have hx : x ∈ (⊤ : Y.Opens) := trivial
  rw [hs'] at hx
  simp only [TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨W, hW, hxW⟩ := hx
  exact ⟨Fintype.equivFin s ⟨W, hW⟩, by simpa using hxW⟩

/-- The kernel of the constant coefficient is the maximal ideal of `κ⟦t⟧`. -/
theorem ker_constantCoeff_eq_maximalIdeal (κ : Type u) [Field κ] :
    RingHom.ker (PowerSeries.constantCoeff (R := κ)) = maximalIdeal (PowerSeries κ) := by
  ext φ
  rw [RingHom.mem_ker, PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton,
    PowerSeries.X_dvd_iff]

end General

section TraitEmbedding

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
  [Finite T]
  {R₁ : Type u} [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
  [IsStrictlyHenselianLocalRing R₁] {κ : Type u} [Field κ] [IsSepClosed κ]
  [HasInvertibleExponent (ULift.{u + 1} T) (Spec (.of κ))]
  {ι : R₁ →+* PowerSeries κ} [IsLocalHom ι]
  {Ω₁ : Type u} [Field Ω₁] [IsAlgClosed Ω₁] {a₁ : R₁ →+* Ω₁}
  {c : Ω₁ →+* traitGenericField κ} {Y Y' : Scheme.{u}}

/-- **Finiteness of nearby cycles through an embedding of traits**: let `R₁` be a strictly
henselian discrete valuation ring with an injective, local and unramified embedding
`ι : R₁ ⟶ κ⟦t⟧` into the power series over a separably closed field `κ`. For a model `N` whose
total space is separated, quasi-compact and locally of finite type over `R₁`, with geometric
generic fibre over an algebraically closed field `Ω₁` mapping to `Ω = (Frac κ⟦t⟧)^alg` compatibly
with `ι`, and special fibre the fibre over the closed point `Spec κ` of `Spec κ⟦t⟧`, the geometric
nearby cycles of `N` carry bounded constructible complexes of `T̲`-modules to bounded
constructible complexes. -/
theorem boundedConstructible_geometricNearbyCycles_of_traitEmbedding
    (hι : Function.Injective ι) (hun : maximalIdeal (PowerSeries κ) = (maximalIdeal R₁).map ι)
    (p : ℕ) [Fact p.Prime] (hp₁ : ∀ n : ℕ, (n : ResidueField R₁) = 0 → p ∣ n)
    (hp : ∀ n : ℕ, (n : κ) = 0 → p ∣ n) (hpT : IsUnit (p : T))
    (ha₁ : Function.Injective a₁) (halg₁ : letI := a₁.toAlgebra; Algebra.IsAlgebraic R₁ Ω₁)
    (hc : c.comp a₁ = (algebraMap (PowerSeries κ) (traitGenericField κ)).comp ι)
    (N : NearbyCyclesModel Y Y') (q₁ : N.total ⟶ Spec (.of R₁)) [LocallyOfFiniteType q₁]
    [QuasiCompact q₁] [IsSeparated q₁] (g₁ : N.generic ⟶ Spec (.of Ω₁))
    (hNj : IsPullback N.j g₁ q₁ (Spec.map (CommRingCat.ofHom a₁))) (p₁ : Y' ⟶ Spec (.of κ))
    (hNi : IsPullback N.i p₁ q₁
      (Spec.map (CommRingCat.ofHom ((PowerSeries.constantCoeff (R := κ)).comp ι))))
    {B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology N.total) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) N.total))}
    (hB : boundedConstructible _ B) :
    boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T) Y')
      ((N.geometric.nearbyCycles (Profinite.continuousMapRingObj T)).obj B) := by
  obtain ⟨Z, gt, q₂, hφ⟩ : ∃ (Z : Scheme.{u}) (gt : Z ⟶ N.total) (q₂ : Z ⟶ trait κ),
      IsPullback gt q₂ q₁ (Spec.map (CommRingCat.ofHom ι)) :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  have : LocallyOfFiniteType q₂ :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hφ ‹_›
  have : QuasiCompact q₂ := MorphismProperty.of_isPullback (P := @QuasiCompact) hφ ‹_›
  have : IsSeparated q₂ := MorphismProperty.of_isPullback (P := @IsSeparated) hφ ‹_›
  obtain ⟨G₂, j₂, g₂, hMj⟩ : ∃ (G₂ : Scheme.{u}) (j₂ : G₂ ⟶ Z)
      (g₂ : G₂ ⟶ Spec (.of (traitGenericField κ))), IsPullback j₂ g₂ q₂ (traitGenericPoint κ) :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  have hw : N.i ≫ q₁ = (p₁ ≫ traitClosedPoint κ) ≫ Spec.map (CommRingCat.ofHom ι) := by
    rw [hNi.w, Category.assoc, traitClosedPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨i₂, hi₂, hi₂'⟩ : ∃ i₂ : Y' ⟶ Z, i₂ ≫ gt = N.i ∧ i₂ ≫ q₂ = p₁ ≫ traitClosedPoint κ :=
    ⟨hφ.lift _ _ hw, hφ.lift_fst _ _ _, hφ.lift_snd _ _ _⟩
  have hMi : IsPullback i₂ p₁ q₂ (traitClosedPoint κ) := by
    refine IsPullback.of_right ?_ hi₂' hφ
    rw [hi₂, traitClosedPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact hNi
  have hgw : (j₂ ≫ gt) ≫ q₁ =
      (g₂ ≫ Spec.map (CommRingCat.ofHom c)) ≫ Spec.map (CommRingCat.ofHom a₁) := by
    rw [Category.assoc, hφ.w, ← Category.assoc, hMj.w, Category.assoc, Category.assoc,
      traitGenericPoint, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hc]
  obtain ⟨ψ, hψ, hψ'⟩ : ∃ ψ : G₂ ⟶ N.generic, ψ ≫ N.j = j₂ ≫ gt ∧
      ψ ≫ g₁ = g₂ ≫ Spec.map (CommRingCat.ofHom c) :=
    ⟨hNj.lift _ _ hgw, hNj.lift_fst _ _ _, hNj.lift_snd _ _ _⟩
  let M : NearbyCyclesModel Z (Over.mk p₁).left := ⟨Z, G₂, j₂, i₂, j₂⟩
  let φ : M.Hom N.geometric gt (𝟙 Y') :=
    { total := gt
      generic := ψ
      comm_j := hψ
      comm_i := (Category.id_comp _).trans hi₂.symm
      comm_ε := hψ }
  have hM : M.IsTraitModel := ⟨⟨q₂, g₂, inferInstance, inferInstance, inferInstance, hMj, hMi⟩⟩
  have hBj := boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ N.j B hB
  have : @LocallyOfFiniteType N.geometric.total _ q₁ := ‹LocallyOfFiniteType q₁›
  have : @QuasiCompact N.geometric.total _ q₁ := ‹QuasiCompact q₁›
  have : @IsSeparated N.geometric.total _ q₁ := ‹IsSeparated q₁›
  have hiso := isIso_pullbackExchange_app_of_isPullback_trait_finite T (R₂ := PowerSeries κ)
    (Ω₂ := traitGenericField κ) (a₂ := algebraMap (PowerSeries κ) (traitGenericField κ))
    (b₂ := PowerSeries.constantCoeff (R := κ)) hι hun p hp₁ hpT ha₁
    (algebraMap_traitGenericField_injective κ) halg₁ (isAlgebraic_traitGenericField κ) hc
    (ker_constantCoeff_eq_maximalIdeal κ) φ q₁ g₁ hNj q₂ g₂ hMj p₁ hMi hφ hψ' B
    ((boundedConstructible_iff_of_finite T _).1 hBj).plusEtaleOrigin
  have hΨ := NearbyCyclesModel.preservesBoundedConstructible_of_isTraitModel_of_finite T hp hpT
    M hM ⟨𝟙 _, Category.comp_id _⟩ _
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ gt B hB)
  exact (boundedConstructible _).prop_of_iso
    ((asIso ((φ.pullbackExchange (Profinite.continuousMapRingObj T)).app B)).symm ≪≫
      (leftDerivedUpperStarId (Profinite.continuousMapRingObj T) Y').app _) hΨ

end TraitEmbedding

section StrictChart

variable {k : Type u} [Field k] [Finite k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}}

variable (ι) in
/-- The special fibre of the chart over the constants: `X^nr_s ⟶ Spec k̄ ≅ Spec κ`, through the
identification `strictTraitResidueEquiv` of the residue field `k̄` of `R^nr` with `κ`. -/
def strictChartSpecialConstants (f : X ⟶ Spec (.of A)) :
    strictChartSpecial ι f ⟶ Spec (.of (endConstants k)) :=
  pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k) ≫
    Spec.map (strictTraitResidueEquiv k).symm.toCommRingCatIso.hom

/-- The special fibre of `X^nr` is its fibre over the closed point of `Spec κ⟦t⟧`, through
`ι' : R^nr ⟶ κ⟦t⟧`. -/
theorem isPullback_strictChartSpecialConstants (f : X ⟶ Spec (.of A)) :
    IsPullback (pullback.fst (strictChartStructure ι f) (strictTraitSpecialPoint k))
      (strictChartSpecialConstants ι f) (strictChartStructure ι f) (Spec.map (CommRingCat.ofHom
        ((PowerSeries.constantCoeff (R := endConstants k)).comp (strictTraitCompletion k)))) := by
  refine (IsPullback.of_hasPullback (strictChartStructure ι f) (strictTraitSpecialPoint k)).of_iso
    (Iso.refl _) (Iso.refl _)
    (asIso (Spec.map (strictTraitResidueEquiv k).symm.toCommRingCatIso.hom)) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.id_comp, asIso_hom, strictChartSpecialConstants]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, asIso_hom]
    rw [← Spec.map_comp, constantCoeff_strictTraitCompletion_comp_iso]

/-- **Deligne's finiteness theorem for the nearby cycles of `M_a`**, finite coefficients: for a
chart `X^nr ⟶ S^nr` that is locally of finite type and quasi-compact, the nearby cycles of the
model `M_a = algebraicTraitNearbyModel ι f` carry bounded constructible complexes of
`T̲`-modules to bounded constructible complexes. -/
theorem boundedConstructible_algebraicTraitNearbyCycles (f : X ⟶ Spec (.of A))
    [LocallyOfFiniteType (strictChartStructure ι f)] [QuasiCompact (strictChartStructure ι f)]
    (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
    [Finite T] (hT : IsUnit (ringChar k : T))
    {K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj (Profinite.continuousMapRingObj T) (strictChart ι f)))}
    (hK : boundedConstructible _ K) :
    boundedConstructible
      (condensedRingObj (Profinite.continuousMapRingObj T) (strictChartSpecial ι f))
      (((algebraicTraitNearbyModel ι f).nearbyCycles (Profinite.continuousMapRingObj T)).obj K) := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have := isAlgClosed_endConstants k
  have : CharP (endConstants k) (ringChar k) :=
    charP_of_injective_ringHom (endConstantsHom k).injective (ringChar k)
  have : Invertible ((ringChar k : ℕ) : ULift.{u + 1} T) := by
    have h : IsUnit ((ringChar k : ℕ) : ULift.{u + 1} T) := by
      have h' := hT.map (ULift.ringEquiv (R := T)).symm
      rwa [map_natCast] at h'
    exact h.invertible
  have : HasInvertibleExponent (ULift.{u + 1} T) (Spec (.of (endConstants k))) :=
    HasInvertibleExponent.spec_of_charP _ (ringChar k)
  have : IsAlgClosed (algebraicGenericClosure k) :=
    AlgebraicClosure.isAlgClosed (endGenericClosure k)
  have : IsLocallyNoetherian (strictChart ι f) :=
    LocallyOfFiniteType.isLocallyNoetherian (strictChartStructure ι f)
  have : CompactSpace (strictChart ι f) :=
    QuasiCompact.compactSpace_of_compactSpace (strictChartStructure ι f)
  have : LocallyOfFiniteType
      (pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k)) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback _ _) ‹_›
  have : QuasiCompact (pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k)) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (IsPullback.of_hasPullback _ _) ‹_›
  have : IsLocallyNoetherian (strictChartSpecial ι f) := LocallyOfFiniteType.isLocallyNoetherian
    (pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k))
  have : CompactSpace (strictChartSpecial ι f) := QuasiCompact.compactSpace_of_compactSpace
    (pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k))
  have : IsNoetherian (strictChartSpecial ι f) := ⟨⟩
  obtain ⟨n, V, hV⟩ := exists_affineOpens_cover_of_compactSpace (strictChart ι f)
  let M : NearbyCyclesModel (strictChart ι f) (Over.mk (strictChartSpecialConstants ι f)).left :=
    algebraicTraitNearbyModel ι f
  refine boundedConstructible_of_openCover _
    (fun a ↦ (M.i ⁻¹ᵁ (V a).1 : (strictChartSpecial ι f).Opens))
    (fun x ↦ hV (M.i.base x)) _ fun a ↦ ?_
  have : IsAffine (V a).1 := (V a).2
  have : IsAffineHom ((V a).1.ι ≫ strictChartStructure ι f) := inferInstance
  have : @LocallyOfFiniteType (M.restrict (V a).1).total _
      ((V a).1.ι ≫ strictChartStructure ι f) :=
    (inferInstance : LocallyOfFiniteType ((V a).1.ι ≫ strictChartStructure ι f))
  have : @QuasiCompact (M.restrict (V a).1).total _ ((V a).1.ι ≫ strictChartStructure ι f) :=
    (inferInstance : QuasiCompact ((V a).1.ι ≫ strictChartStructure ι f))
  have : @IsSeparated (M.restrict (V a).1).total _ ((V a).1.ι ≫ strictChartStructure ι f) :=
    (IsSeparated.of_isAffineHom ((V a).1.ι ≫ strictChartStructure ι f))
  have := NearbyCyclesModel.isIso_pullbackExchange_restrictHom
    (Profinite.continuousMapRingObj T) M (V a).1
  refine (boundedConstructible _).prop_of_iso
    ((asIso ((M.restrictHom (V a).1).pullbackExchange
      (Profinite.continuousMapRingObj T))).app K).symm ?_
  exact boundedConstructible_geometricNearbyCycles_of_traitEmbedding T
    (ι := strictTraitCompletion k)
    (a₁ := (algebraMap (endUnramifiedField k) (algebraicGenericClosure k)).comp
      (endStrictRing k).subtype)
    (c := algebraicCompletionHom k)
    (strictTraitCompletion_injective k) (maximalIdeal_powerSeries_eq_map_strictTraitCompletion k)
    (ringChar k) (ringChar_dvd_of_residueField k) (ringChar_dvd_of_endConstants k) hT
    (injective_strictRing_algebraicGenericClosure k)
    (isAlgebraic_strictRing_algebraicGenericClosure k)
    (algebraicCompletionHom_comp_strict k) (M.restrict (V a).1)
    ((V a).1.ι ≫ strictChartStructure ι f)
    ((M.j ⁻¹ᵁ (V a).1).ι ≫
      pullback.snd (strictChartGenericPoint ι f) (Spec.map (CommRingCat.ofHom
        (algebraMap (endUnramifiedField k) (algebraicGenericClosure k)))))
    ((isPullback_morphismRestrict M.j _).paste_vert (isPullback_algebraicTraitNearbyModel_j f))
    ((M.i ⁻¹ᵁ (V a).1).ι ≫ strictChartSpecialConstants ι f)
    ((isPullback_morphismRestrict M.i _).paste_vert (isPullback_strictChartSpecialConstants f))
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ K hK)

end StrictChart

/-- **Bounded constructibility of the nearby cycles of strict charts**: the statement
`StrictChartNearbyConstructibleStatement`. The generic-fibre comparison identifies the nearby
cycles of `traitNearbyModel ι f` with those of `algebraicTraitNearbyModel ι f`
(`nearbyGenericFibreComparison_spec`), and these are bounded constructible by
`boundedConstructible_algebraicTraitNearbyCycles`. -/
theorem strictChartNearbyConstructible : StrictChartNearbyConstructibleStatement.{u} := by
  intro k _ _ A _ ι X f _ _ T _ _ _ _ _ hT K hK
  have hiso := ((nearbyGenericFibreComparison_spec k).2 (Profinite.continuousMapRingObj T) A ι X
    f).1 K
  exact (boundedConstructible _).prop_of_iso (asIso (nearbyGenericFibreComparison _ ι f K)).symm
    (boundedConstructible_algebraicTraitNearbyCycles f T hT hK)

end Langlands.Henniart.Laumon
