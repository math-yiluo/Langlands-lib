import Langlands.AlgebraicGeometry.SmoothFieldNormalCompactification
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import WeilConjectures.Blowup.Density

/-! # Smooth field compactifications with Cartier boundary -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Langlands.AlgebraicGeometry

private theorem normalization_open_preimage {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsOpenImmersion i] [QuasiCompact i] :
    i.toNormalization.opensRange = i.fromNormalization ⁻¹ᵁ i.opensRange := by
  let a := (pullback.snd i i).toNormalization ≫ i.normalizationPullback i
  have h : a ≫ pullback.fst i.fromNormalization i =
      pullback.fst i i ≫ i.toNormalization :=
    i.toNormalization_normalizationPullback_fst i
  ext x
  change x ∈ Set.range i.toNormalization ↔ x ∈ i.fromNormalization ⁻¹' Set.range i
  have range_comp_of_iso {A B C : Scheme.{u}} (f : A ⟶ B) [IsIso f] (g : B ⟶ C) :
      Set.range (f ≫ g) = Set.range g := by
    change Set.range (g ∘ f) = Set.range g
    exact f.surjective.range_comp g
  have : IsIso a := inferInstanceAs
    (IsIso ((pullback.snd i i).toNormalization ≫ i.normalizationPullback i))
  rw [← Scheme.Pullback.range_fst, ← range_comp_of_iso (pullback.fst i i) i.toNormalization,
    ← h, range_comp_of_iso]

private theorem invertible_comap_affine {X Y : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Y) [IsAffineHom f] [IsSchemeTheoreticallyDominant f]
    {I : Y.IdealSheafData} (hI : I.IsInvertible) : (I.comap f).IsInvertible := by
  intro x
  obtain ⟨U, hxU, a, ha, hgen⟩ := hI (f x)
  refine ⟨⟨f ⁻¹ᵁ U.1, U.2.preimage f⟩, hxU, (f.app U.1) a, ?_, ?_⟩
  · have : Nonempty (f ⁻¹ᵁ U.1 : X.Opens) := ⟨⟨x, hxU⟩⟩
    have : Nonempty U.1 := ⟨⟨f x, hxU⟩⟩
    have : IsDomain Γ(X, f ⁻¹ᵁ U.1) := inferInstance
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun h ↦
      map_ne_zero_of_mem_nonZeroDivisors (f.app U.1).hom (f.app_injective U.1) ha h
  · rw [Scheme.IdealSheafData.ideal_comap_appLE I f U ⟨f ⁻¹ᵁ U.1, U.2.preimage f⟩ le_rfl,
      hgen, Ideal.map_span, Set.image_singleton, ← f.app_eq_appLE]

/-- A proper compactification with integral normal ambient scheme and invertible boundary
ideal. The boundary is recorded as the complement of the original open immersion. -/
abbrev SmoothFieldCartierBoundaryCompactification {k : Type u} [Field k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) :=
  {c : Compactification p // IsIntegral c.Z ∧ IsDominant c.i ∧
    (∀ z : c.Z, IsIntegrallyClosed (c.Z.presheaf.stalk z)) ∧
    ∃ I : c.Z.IdealSheafData, I.IsInvertible ∧ I.support.compl = c.i.opensRange}

set_option backward.isDefEq.respectTransparency false in
/-- Blow up the closed complement of the dense open and normalize in that open. -/
def smoothFieldCartierBoundaryCompactification {k : Type u} [Field k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] [IsSeparated p] [QuasiCompact p] [ConnectedSpace X] :
    SmoothFieldCartierBoundaryCompactification p := by
  let c := smoothFieldNormalCompactification p
  letI : IsProper c.g := c.isProper
  letI : IsOpenImmersion c.i := c.isOpenImmersion
  letI : IsLocallyNoetherian c.Z := LocallyOfFiniteType.isLocallyNoetherian c.g
  have : IsRegular X := IsRegular.of_smooth p
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsIntegral X := IsRegular.isIntegral X
  let I : c.Z.IdealSheafData := .vanishingIdeal c.i.opensRange.compl
  let U := I.support.compl
  have hU : c.i.opensRange = U := by
    ext z
    simp [U, I]
  letI : IsIso (I.blowupMap ∣_ U) := I.isIso_blowupMap_restrict_support_compl
  let lift : X ≅ (I.blowupMap ⁻¹ᵁ U).toScheme :=
    c.i.isoOpensRange ≪≫ c.Z.isoOfEq hU ≪≫ (asIso (I.blowupMap ∣_ U)).symm
  let j : X ⟶ I.blowup := lift.hom ≫ (I.blowupMap ⁻¹ᵁ U).ι
  have hj : j ≫ I.blowupMap = c.i := by
    simp only [j, lift, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc,
      ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, Scheme.isoOfEq_hom_ι,
      Scheme.Hom.isoOpensRange_hom_ι]
  have hr : j.opensRange = I.blowupMap ⁻¹ᵁ U := by
    simp only [j, Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_of_isIso,
      Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (lift.hom ≫ _))
  have : IsLocallyNoetherian I.blowup := LocallyOfFiniteType.isLocallyNoetherian I.blowupMap
  let q := I.blowupMap ≫ c.g
  have : IsProper q := inferInstanceAs (IsProper (I.blowupMap ≫ c.g))
  have hq : j ≫ q = p := by
    change j ≫ I.blowupMap ≫ c.g = p
    rw [← Category.assoc, hj, ← c.comm]
  have : QuasiCompact j := by
    have : QuasiCompact (j ≫ q) := by rw [hq]; infer_instance
    exact QuasiCompact.of_comp j q
  have : IsSchemeTheoreticallyDominant j := by
    rw [show j = lift.hom ≫ (I.blowupMap ⁻¹ᵁ U).ι from rfl]
    have := I.isSchemeTheoreticallyDominant_blowupMap_preimage_compl_support
    infer_instance
  have : IsReduced I.blowup := IsSchemeTheoreticallyDominant.isReduced j
  have : IsDominant j.fromNormalization := by
    have : IsDominant (j.toNormalization ≫ j.fromNormalization) :=
      j.toNormalization_fromNormalization.symm ▸ (inferInstance : IsDominant j)
    exact IsDominant.of_comp j.toNormalization j.fromNormalization
  have : IsSchemeTheoreticallyDominant j.fromNormalization := .of_isDominant _
  have : IsFinite j.fromNormalization := j.isFinite_fromNormalization q
  let d : Compactification p :=
    { Z := j.normalization
      g := j.fromNormalization ≫ q
      i := j.toNormalization
      comm := by rw [Scheme.Hom.toNormalization_fromNormalization_assoc, hq]
      isProper := inferInstance
      isOpenImmersion := inferInstance }
  let J := (I.comap I.blowupMap).comap j.fromNormalization
  refine ⟨d, inferInstanceAs (IsIntegral j.normalization),
    inferInstanceAs (IsDominant j.toNormalization),
    j.isIntegrallyClosed_stalk_normalization (IsRegular.isIntegrallyClosed_stalk (X := X)),
    J, invertible_comap_affine _ I.isInvertible_comap_blowupMap, ?_⟩
  change J.support.compl = j.toNormalization.opensRange
  rw [normalization_open_preimage j, hr]
  ext z
  simp [J, U, Scheme.IdealSheafData.support_comap]

set_option backward.isDefEq.respectTransparency false in
/-- Every boundary point of this compactification specializes from a height-one
boundary point. -/
theorem exists_boundary_height_one_of_mem_boundary {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    (d : SmoothFieldCartierBoundaryCompactification p)
    (z : d.val.Z) (hz : z ∉ d.val.i.opensRange) :
    ∃ ξ : d.val.Z, ξ ∉ d.val.i.opensRange ∧ ξ ⤳ z ∧
      ringKrullDim (d.val.Z.presheaf.stalk ξ) = 1 := by
  have : IsIntegral d.val.Z := d.property.1
  have : IsProper d.val.g := d.val.isProper
  have : IsLocallyNoetherian d.val.Z := LocallyOfFiniteType.isLocallyNoetherian d.val.g
  obtain ⟨I, hI, hIrange⟩ := d.property.2.2.2
  obtain ⟨U, hzU, a, ha, hgen⟩ := hI z
  have hzI : z ∈ I.support := by
    rw [← hIrange] at hz
    exact not_not.mp hz
  let P := U.2.primeIdealOf ⟨z, hzU⟩
  have hPz : U.2.fromSpec P = z := U.2.fromSpec_primeIdealOf ⟨z, hzU⟩
  have hP : Ideal.span {a} ≤ P.asIdeal := by
    have h := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) hzU).mp hzI
    change P ∈ PrimeSpectrum.zeroLocus (Ideal.span {a} : Set Γ(d.val.Z, U.1))
    rw [← U.2.fromSpec_preimage_zeroLocus]
    change U.2.fromSpec P ∈ d.val.Z.zeroLocus (Ideal.span {a} : Set Γ(d.val.Z, U.1))
    rw [hPz]
    rwa [hgen] at h
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hP
  have := hQ.1.1
  let q : PrimeSpectrum Γ(d.val.Z, U.1) := ⟨Q, hQ.1.1⟩
  let ξ := U.2.fromSpec q
  have hξU : ξ ∈ U.1 := by
    have h : ξ ∈ Set.range U.2.fromSpec := ⟨q, rfl⟩
    rwa [IsAffineOpen.range_fromSpec U.2] at h
  have hξI : ξ ∈ I.support := by
    apply (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) hξU).mpr
    rw [hgen]
    change q ∈ U.2.fromSpec ⁻¹' d.val.Z.zeroLocus (Ideal.span {a} : Set Γ(d.val.Z, U.1))
    rw [U.2.fromSpec_preimage_zeroLocus]
    exact hQ.1.2
  have hξz : ξ ⤳ z := by
    rw [← hPz]
    exact ((PrimeSpectrum.le_iff_specializes q P).mp hQP).map U.2.fromSpec.continuous
  have : Nonempty U.1 := ⟨⟨z, hzU⟩⟩
  have : IsDomain Γ(d.val.Z, U.1) := inferInstance
  have : IsNoetherianRing Γ(d.val.Z, U.1) := IsLocallyNoetherian.component_noetherian U
  have hle : Q.height ≤ 1 := by
    simpa using Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_singleton a) hQ
  have hne : Q.height ≠ 0 := by
    intro h
    have he : Q = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) <|
      by simpa [he] using hQ.1.2 (Ideal.mem_span_singleton_self a)
  have hheight : Q.height = 1 := le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne)
  let : Algebra Γ(d.val.Z, U.1) (d.val.Z.presheaf.stalk ξ) :=
    TopCat.Presheaf.algebra_section_stalk d.val.Z.presheaf ⟨ξ, hξU⟩
  have : IsLocalization.AtPrime (d.val.Z.presheaf.stalk ξ) Q :=
    U.2.isLocalization_stalk' q hξU
  refine ⟨ξ, hIrange ▸ not_not_intro hξI, hξz, ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q, hheight]
  rfl

/-- If the original scheme is nonproper, its Cartier boundary has a height-one point. -/
theorem exists_boundary_height_one_of_not_proper {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    (d : SmoothFieldCartierBoundaryCompactification p) (hp : ¬IsProper p) :
    ∃ ξ : d.val.Z, ξ ∉ d.val.i.opensRange ∧
      ringKrullDim (d.val.Z.presheaf.stalk ξ) = 1 := by
  have : IsOpenImmersion d.val.i := d.val.isOpenImmersion
  have : IsProper d.val.g := d.val.isProper
  by_contra! h
  have hr : d.val.i.opensRange = ⊤ := by
    apply top_unique
    intro z _
    by_contra hz
    obtain ⟨ξ, hξ, _, hdim⟩ := exists_boundary_height_one_of_mem_boundary d z hz
    exact h ξ hξ hdim
  have := isIso_of_isOpenImmersion_of_opensRange_eq_top d.val.i hr
  apply hp
  rw [d.val.comm]
  infer_instance

end Langlands.AlgebraicGeometry
