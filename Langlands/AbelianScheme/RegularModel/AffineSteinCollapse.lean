import Langlands.AbelianScheme.RegularModel.FiniteModificationGluing
import Langlands.AbelianScheme.RegularModel.ProjectiveCartierCollapse
import Langlands.AbelianScheme.RegularModel.VerticalCurveContraction
import WeilConjectures.AlgebraicGeometry.HenselianConnectedness
import WeilConjectures.AlgebraicGeometry.SteinUniversallyClosedFactor

/-! # Affine Stein factorization around a collapsed point -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace Langlands.AbelianScheme

variable {X S : Scheme.{u}}

/-- The finite morphism in the Stein factorization of a proper morphism to an
Noetherian affine scheme, expressed using the canonical affine presentation
of the base. -/
noncomputable def collapseSteinMap [IsAffine S] (p : X ⟶ S) : Spec Γ(X, ⊤) ⟶ S :=
  (p ≫ S.toSpecΓ).steinFactorizationBase ≫ inv S.toSpecΓ

@[reassoc, simp]
theorem toSpecΓ_collapseSteinMap [IsAffine S] (p : X ⟶ S) :
    X.toSpecΓ ≫ collapseSteinMap p = p := by
  simp [collapseSteinMap]

/-- For a proper morphism to a Noetherian affine scheme, the finite part of the
Stein factorization is finite and the canonical map to the spectrum of global
functions is proper and surjective. -/
theorem collapseSteinMap_properties [IsAffine S] [IsLocallyNoetherian S] (p : X ⟶ S)
    [IsProper p] :
    IsFinite (collapseSteinMap p) ∧ IsProper X.toSpecΓ ∧ Surjective X.toSpecΓ := by
  let r := p ≫ S.toSpecΓ
  have : IsNoetherianRing Γ(S, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S⟩
  have : IsProper r := inferInstanceAs (IsProper (p ≫ S.toSpecΓ))
  have : IsFinite r.steinFactorizationBase := r.isFinite_steinFactorizationBase
  exact ⟨inferInstanceAs (IsFinite (r.steinFactorizationBase ≫ inv S.toSpecΓ)),
    r.steinFactorization_affine.2.1, (stein_universally_closed_factor r).2.2.2.1⟩

/-- A proper collapse with irreducible fibre over a closed point has a unique
point over that point in the affine Stein factorization. The reduced set of
points in the original fibre is preserved by this factorization. -/
theorem exists_unique_collapseSteinPoint [IsAffine S] [IsLocallyNoetherian S]
    (p : X ⟶ S) [IsProper p] (z : S) (hz : IsClosed ({z} : Set S))
    (hF : IsIrreducible (p ⁻¹' ({z} : Set S))) :
    IsFinite (collapseSteinMap p) ∧ IsProper X.toSpecΓ ∧ Surjective X.toSpecΓ ∧
      ∃ w : Spec Γ(X, ⊤), IsClosed ({w} : Set (Spec Γ(X, ⊤))) ∧
        collapseSteinMap p ⁻¹' {z} = {w} ∧ X.toSpecΓ ⁻¹' {w} = p ⁻¹' {z} := by
  let r := p ≫ S.toSpecΓ
  have : IsNoetherianRing Γ(S, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S⟩
  have : IsProper r := inferInstanceAs (IsProper (p ≫ S.toSpecΓ))
  have : IsFinite r.steinFactorizationBase := r.isFinite_steinFactorizationBase
  have : IsFinite (collapseSteinMap p) := inferInstanceAs (IsFinite (r.steinFactorizationBase ≫ inv S.toSpecΓ))
  have : IsProper X.toSpecΓ := r.steinFactorization_affine.2.1
  have : Surjective X.toSpecΓ := (stein_universally_closed_factor r).2.2.2.1
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  let a := collapseSteinMap p
  let q := X.toSpecΓ
  have he : a ⁻¹' {z} = q '' (p ⁻¹' {z}) := by
    rw [← toSpecΓ_collapseSteinMap p, Scheme.Hom.comp_base, TopCat.coe_comp,
      Set.preimage_comp, Set.image_preimage_eq _ q.surjective]
  have hF' : IsIrreducible (a ⁻¹' {z}) := by rw [he]; exact hF.image q q.continuous.continuousOn
  have hf := a.finite_preimage_singleton z
  have hc : a ⁻¹' {z} ⊆ closedPoints (Spec Γ(X, ⊤)) := by
    intro w hw
    obtain ⟨w', hw'⟩ := (a.range_fiberι z).symm ▸ hw
    have : Finite (a ⁻¹' ({z} : Set S)) := hf.to_subtype
    have : Finite (a.fiber z) := Finite.of_injective
      (fun t ↦ (⟨a.fiberι z t, (a.fiberHomeo z t).2⟩ : a ⁻¹' ({z} : Set S)))
      (fun _ _ h ↦ (a.fiberι z).isEmbedding.injective (congrArg Subtype.val h))
    have : JacobsonSpace (a.fiber z) := inferInstance
    have : IsClosedImmersion (S.fromSpecResidueField z) := isClosed_singleton_iff_isClosedImmersion.mp hz
    have : IsClosedImmersion (a.fiberι z) := inferInstanceAs
      (IsClosedImmersion (pullback.fst a (S.fromSpecResidueField z)))
    have : IsClosed ({w'} : Set (a.fiber z)) := isClosed_discrete _
    simpa [hw'] using (a.fiberι z).isClosedMap _ this
  have hsingle := (hf.isDiscrete_of_subset_closedPoints hc).subsingleton_of_isPreirreducible hF'.2
  obtain ⟨w, hw⟩ := hF'.1
  have hEq : a ⁻¹' {z} = {w} := Set.eq_singleton_iff_unique_mem.mpr ⟨hw, fun _ hy ↦ hsingle hy hw⟩
  refine ⟨w, hc hw, hEq, ?_⟩
  rw [← hEq, ← Set.preimage_comp]
  change (q ≫ a) ⁻¹' {z} = _
  rw [toSpecΓ_collapseSteinMap]

private theorem range_of_affineModificationChart {Z Y W : Scheme.{u}}
    (U : Z.Opens) {m : Y ⟶ Z} {a : W ⟶ U.toScheme} {i : W ⟶ Y}
    (h : IsPullback a i U.ι m) :
    Set.range i = m ⁻¹' (U : Set Z) := by
  rw [← h.flip.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, Set.range_eq_univ.mpr h.flip.isoPullback.hom.surjective,
    Set.image_univ, IsOpenImmersion.range_pullbackFst U.ι m, Scheme.Opens.opensRange_ι]
  rfl

/-- Suppose the affine Stein chart is regular at each point whose fibre has the
same underlying set as the curve. Gluing it over the original proper image gives
a regular proper contraction. -/
theorem CurveCollapse.nonempty_verticalCurveContraction_of_regular_stein
    {E : Scheme.{u}} [IrreducibleSpace E] [IsRegular X] [IsLocallyNoetherian S]
    {x : X ⟶ S} [IsProper x] {k : E ⟶ X} (d : CurveCollapse x k)
    (U : d.target.Opens) (hU : IsAffineOpen U) (hzU : d.point ∈ U)
    (hreg : ∀ w : Spec Γ((d.hom ⁻¹ᵁ U).toScheme, ⊤),
      (d.hom ⁻¹ᵁ U).toScheme.toSpecΓ ⁻¹' {w} = (d.hom ⁻¹ᵁ U).ι ⁻¹' Set.range k →
        IsRegularLocalRing ((Spec Γ((d.hom ⁻¹ᵁ U).toScheme, ⊤)).presheaf.stalk w)) :
    Nonempty (VerticalCurveContraction x k) := by
  classical
  have : IsAffine U.toScheme := hU
  let Z := d.target
  let f := d.hom
  let z := d.point
  let V : Z.Opens := ⟨{z}ᶜ, d.isClosed.isOpen_compl⟩
  let A := f ⁻¹ᵁ U
  let B := f ⁻¹ᵁ V
  let p := f ∣_ U
  let q := A.toScheme.toSpecΓ
  let a := collapseSteinMap p
  let T := Spec Γ(A.toScheme, ⊤)
  let zU : U.toScheme := ⟨z, hzU⟩
  have := d.isProper
  have : IsProper (f ≫ d.structureMap) := d.over_base.symm ▸ (inferInstance : IsProper x)
  have : IsProper f := IsProper.of_comp f d.structureMap
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian d.structureMap
  have : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian U.ι
  have : IsIso (f ∣_ V) := d.isIso_compl
  have hUV : U ⊔ V = ⊤ := eq_top_iff.mpr fun t _ ↦
    if h : t = z then Or.inl (h.symm ▸ hzU) else Or.inr h
  have hkA : Set.range k ⊆ Set.range A.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨e, rfl⟩
    have he : k e ∈ f ⁻¹' {z} := d.preimage_point ▸ Set.mem_range_self e
    change f (k e) ∈ U
    rw [show f (k e) = z from he]
    exact hzU
  let kA := IsOpenImmersion.lift A.ι k hkA
  have hkA' : kA ≫ A.ι = k := IsOpenImmersion.lift_fac _ _ _
  have hfibre : p ⁻¹' {zU} = Set.range kA := by
    ext t
    change p t = zU ↔ t ∈ Set.range kA
    have hp : U.ι (p t) = f (A.ι t) :=
      congrArg (fun h : A.toScheme ⟶ Z ↦ h t) (morphismRestrict_ι f U)
    rw [← U.ι.isEmbedding.injective.eq_iff, hp]
    change A.ι t ∈ f ⁻¹' {z} ↔ _
    rw [d.preimage_point]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, A.ι.isEmbedding.injective ?_⟩
      rwa [← Scheme.Hom.comp_apply, hkA']
    · rintro ⟨b, rfl⟩
      exact ⟨b, congrArg (fun h : E ⟶ X ↦ h b) hkA'.symm⟩
  have hpF : IsIrreducible (p ⁻¹' {zU}) := by
    rw [hfibre, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ E).image kA kA.continuous.continuousOn
  have hzUclosed : IsClosed ({zU} : Set U.toScheme) := by
    convert d.isClosed.preimage U.ι.continuous using 1
    ext t
    exact U.ι.isEmbedding.injective.eq_iff.symm
  obtain ⟨ha, hqP, hqs, w, hw, hwa, hwq⟩ := exists_unique_collapseSteinPoint p zU hzUclosed hpF
  have := ha
  have := hqP
  have := hqs
  have : IsReduced T := by
    have : IsReduced X := isReduced_of_isReduced_stalk X
    have : IsReduced A.toScheme := isReduced_of_isOpenImmersion A.ι
    change IsReduced (Spec Γ(A.toScheme, ⊤))
    infer_instance
  have hqa : q ≫ a = p := toSpecΓ_collapseSteinMap p
  have : IsIso (pullback.fst (Scheme.Opens.infHomLeft U V) (q ≫ a)) := by
    rw [hqa]
    exact isIso_pullback_fst_infHomLeft f U V
  have : IsIso (pullback.fst (Scheme.Opens.infHomLeft U V) a) :=
    isIso_steinFactorization_pullback_fst q a (Scheme.Opens.infHomLeft U V)
  obtain ⟨Y, m, l, r, hm, hl, hr, hleft, hright⟩ := exists_finite_modification_gluing U V hUV a
  have := hm
  have := hl
  have := hr
  obtain ⟨b, hb, hbU, hright'⟩ := exists_lift_to_glued_modification f U V hUV hleft hright q hqa
  have hlrange := range_of_affineModificationChart U hleft
  have hrrange := range_of_affineModificationChart V hright
  have hpre : m ⁻¹' {z} = {l w} := by
    ext t
    have hlw : m (l w) = z := by
      have ha' : a w = zU := by
        have hw' : w ∈ collapseSteinMap p ⁻¹' {zU} := hwa ▸ Set.mem_singleton w
        exact hw'
      have he := congrArg (fun h : T ⟶ Z ↦ h w) hleft.w
      simpa only [Scheme.Hom.comp_apply, ha', zU, Scheme.Opens.ι_apply] using he.symm
    refine ⟨fun ht ↦ ?_, ?_⟩
    · have htU : t ∈ Set.range l := hlrange.symm ▸ (show m t ∈ U from by
        rw [show m t = z from ht]; exact hzU)
      obtain ⟨s, rfl⟩ := htU
      have hs : a s = zU := U.ι.isEmbedding.injective (by
        have he := congrArg (fun h : T ⟶ Z ↦ h s) hleft.w
        exact he.trans ht)
      change l s ∈ ({l w} : Set Y)
      have hs' : s ∈ ({w} : Set T) := by
        rw [← hwa]
        exact hs
      exact Set.mem_singleton_iff.mpr (congrArg l (Set.mem_singleton_iff.mp hs'))
    · rintro (rfl : t = l w)
      exact hlw
  have hwclosed : IsClosed ({l w} : Set Y) := hpre ▸ d.isClosed.preimage m.continuous
  have hwB : b ⁻¹' {l w} = Set.range k := by
    rw [← hpre, ← Set.preimage_comp]
    change (b ≫ m) ⁻¹' {z} = _
    rw [hb]
    exact d.preimage_point
  have hrV : r.opensRange = ⟨{l w}ᶜ, hwclosed.isOpen_compl⟩ := by
    ext t
    change t ∈ Set.range r ↔ t ∉ ({l w} : Set Y)
    rw [hrrange, ← hpre]
    rfl
  have hIso : IsIso (b ∣_ r.opensRange) := by
    have : IsIso (pullback.snd b r) := by
      have h := hright'.flip.isoPullback_hom_snd
      have : IsIso (hright'.flip.isoPullback.hom ≫ pullback.snd b r) := by
        rw [h]
        infer_instance
      exact IsIso.of_isIso_comp_left hright'.flip.isoPullback.hom (pullback.snd b r)
    exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
      (morphismRestrictOpensRange b r)).mpr inferInstance
  have hwk : q ⁻¹' {w} = A.ι ⁻¹' Set.range k := by
    rw [hwq, hfibre]
    ext t
    refine ⟨?_, ?_⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b, by rw [← hkA', Scheme.Hom.comp_apply]⟩
    · rintro ⟨b, hb⟩
      refine ⟨b, A.ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hkA']
      exact hb
  have hregw : IsRegularLocalRing (T.presheaf.stalk w) := hreg w hwk
  have : IsRegular V.toScheme := by
    let e := inv (f ∣_ V) ≫ B.ι
    exact ⟨fun v ↦ IsRegularLocalRing.of_ringEquiv (asIso (e.stalkMap v)).commRingCatIsoToRingEquiv⟩
  have hy : IsRegular Y := ⟨fun t ↦ by
    by_cases ht : m t ∈ V
    · obtain ⟨s, rfl⟩ : t ∈ Set.range r := by
        rw [hrrange]
        exact ht
      exact IsRegularLocalRing.of_ringEquiv (asIso (r.stalkMap s)).commRingCatIsoToRingEquiv.symm
    · have htz : t ∈ m ⁻¹' {z} := by
        by_contra h
        exact ht h
      rw [hpre] at htz
      obtain rfl : t = l w := htz
      exact IsRegularLocalRing.of_ringEquiv (asIso (l.stalkMap w)).commRingCatIsoToRingEquiv.symm⟩
  exact ⟨⟨Y, m ≫ d.structureMap, b, l w, hwclosed, by rw [← Category.assoc, hb, d.over_base],
    hy, inferInstance, hwB, hrV ▸ hIso⟩⟩

end Langlands.AbelianScheme
