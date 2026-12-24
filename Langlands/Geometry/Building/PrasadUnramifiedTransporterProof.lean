import Langlands.Geometry.Building.PrasadUnramifiedTransporterStatement
import Langlands.Geometry.Building.ApartmentConjugacyFixingIntersectionProof
import Langlands.Geometry.Building.ApartmentQuotientSegment
import Langlands.Geometry.Building.IntegerBuildingFacetOrder
import Langlands.Geometry.Building.Kottwitz.UnramifiedChamberExactSequenceReduction
import Langlands.Geometry.Building.UnramifiedSimplyConnectedNormalizerAffineWeylProof
import Langlands.Geometry.Building.UnramifiedZeroPointsGaloisStability

/-! # Galois compatibility by transport of incident chambers -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open AffineRootSystem AffineRootSystem.GalleryGeometry
open private exists_maximal_facet_zero from
  Langlands.Geometry.Building.ApartmentConjugacyFixingIntersectionProof

namespace PrasadTransport

section Geometry

variable {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  {Ψ : Set (A →ᵃ[ℝ] ℝ)} {p x y : A}

/-- Signs restricted to the walls through `p`. -/
private def Agree (Ψ : Set (A →ᵃ[ℝ] ℝ)) (p x y : A) : Prop :=
  ∀ ψ ∈ Ψ, ψ p = 0 → SignType.sign (ψ x) = SignType.sign (ψ y)

private theorem Agree.map (h : Agree Ψ p x y) {e : A ≃ᵃ[ℝ] A} (he : e ∈ rootStabilizer Ψ) :
    Agree Ψ (e p) (e x) (e y) := fun ψ hψ hz => h _ ((comp_mem_iff he ψ).2 hψ) hz

private theorem Agree.at_fixed (h : Agree Ψ p x y) {e : A ≃ᵃ[ℝ] A}
    (he : e ∈ rootStabilizer Ψ) (hp : e p = p) : Agree Ψ p (e x) (e y) := by
  simpa only [hp] using h.map he

private theorem project (hΨ : IsLocallyFiniteReflectionArrangement Ψ)
    (p : A) (hx : IsRegular Ψ x) :
    ∃ z, IsRegular Ψ z ∧ p ∈ facetClosure Ψ z ∧ Agree Ψ p z x := by
  obtain ⟨t, ht, hs⟩ := exists_pos_of_eventually (eventually_sign_smul_vadd hΨ p (x -ᵥ p))
  let z := t • (x -ᵥ p) +ᵥ p
  have hz (ψ : A →ᵃ[ℝ] ℝ) (hp : ψ p = 0) : ψ z = t * ψ x := by
    dsimp [z]
    rw [GalleryGeometry.apply_smul_vadd, AffineMap.linear_apply_vsub, vsub_eq_sub,
      hp, sub_zero, zero_add]
  refine ⟨z, ?_, ?_, ?_⟩
  · intro ψ hψ
    by_cases hp : ψ p = 0
    · rw [hz ψ hp]
      exact mul_ne_zero ht.ne' (hx ψ hψ)
    · intro heq
      have hh := hs ψ hψ hp
      change SignType.sign (ψ z) = _ at hh
      rw [heq, sign_zero, eq_comm, sign_eq_zero_iff] at hh
      exact hp hh
  · intro ψ hψ
    by_cases hp : ψ p = 0
    · exact .inl (by rw [hp, sign_zero])
    exact .inr (hs ψ hψ hp).symm
  · intro ψ hψ hp
    rw [hz ψ hp]
    rcases lt_or_gt_of_ne (hx ψ hψ) with hn | hn
    · rw [sign_neg (mul_neg_of_pos_of_neg ht hn), sign_neg hn]
    · rw [sign_pos (mul_pos ht hn), sign_pos hn]

private theorem align (hΨ : IsLocallyFiniteReflectionArrangement Ψ)
    (p : A) (hx : IsRegular Ψ x) (hy : IsRegular Ψ y) :
    ∃ w : affineWeylGroup Ψ, w.val p = p ∧ Agree Ψ p (w.val x) y := by
  obtain ⟨a, ha, hpa, hax⟩ := project hΨ p hx
  obtain ⟨b, hb, hpb, hby⟩ := project hΨ p hy
  obtain ⟨w, hwp, hw⟩ := exists_facetRel_fixing hΨ ha hb hpa hpb
  have hwa := hax.at_fixed (affineWeylGroup_le_rootStabilizer Ψ w.property) hwp
  exact ⟨w, hwp, fun ψ hψ hz => (hwa ψ hψ hz).symm.trans ((hw ψ hψ).trans (hby ψ hψ hz))⟩

private theorem rigid (hΨ : IsLocallyFiniteReflectionArrangement Ψ)
    (hx : IsRegular Ψ x) (w : affineWeylGroup Ψ) (hp : w.val p = p)
    (h : Agree Ψ p x (w.val x)) : w = 1 := by
  obtain ⟨a, ha, hpa, hax⟩ := project hΨ p hx
  have hw := affineWeylGroup_le_rootStabilizer Ψ w.property
  have hwa := hax.at_fixed hw hp
  have hpwa : p ∈ facetClosure Ψ (w.val a) := by
    simpa only [hp] using (mem_facetClosure_apply_iff hw p a).2 hpa
  have hr : facetRel Ψ a (w.val a) := by
    intro ψ hψ
    by_cases hz : ψ p = 0
    · exact (hax ψ hψ hz).trans ((h ψ hψ hz).trans (hwa ψ hψ hz).symm)
    have hn := mt sign_eq_zero_iff.mp hz
    exact ((hpa ψ hψ).resolve_left hn).symm.trans ((hpwa ψ hψ).resolve_left hn)
  have hfix : w.val '' facet Ψ a = facet Ψ a := by
    rw [image_facet hw, facet_eq_facet_iff.2 hr]
  obtain ⟨hgen, -⟩ := affineReflectionGalleryGeometry V A Ψ hΨ a ha
  exact chamber_stabilizer_eq_one ReflectionGallery.reflectionGalleryFreeness
    (⟨facet Ψ a, ⟨a, ha, rfl⟩⟩ : Chambers Ψ) (mem_facet_self Ψ a) hgen w hfix

/-- A short segment in a direction on which all walls through `p` vanish
stays in its facet. -/
private theorem short (hΨ : IsLocallyFiniteReflectionArrangement Ψ)
    (hz : ∀ ψ ∈ Ψ, ψ p = 0 → ψ x = 0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ AffineMap.lineMap p x t ∈ facet Ψ p := by
  obtain ⟨t, ht, hs, ht'⟩ := exists_pos_of_eventually
      ((eventually_sign_smul_vadd hΨ p (x -ᵥ p)).and
        (show ∀ᶠ s : ℝ in 𝓝 0, s < 1 from eventually_lt_nhds (by norm_num)))
  refine ⟨t, ht, ht'.le, ?_⟩
  intro ψ hψ
  rw [AffineMap.lineMap_apply]
  by_cases hp : ψ p = 0
  · rw [GalleryGeometry.apply_smul_vadd, AffineMap.linear_apply_vsub, vsub_eq_sub,
      hp, hz ψ hψ hp]
    simp
  exact (hs ψ hψ hp).symm

private theorem endpoint {t : ℝ} (ht : 0 < t)
    (h : AffineMap.lineMap p x t = AffineMap.lineMap p y t) : x = y := by
  rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply] at h
  have hv := smul_right_injective V ht.ne' (vadd_right_cancel p h)
  simpa only [vsub_vadd] using congrArg (· +ᵥ p) hv

private theorem weyl_fix (hΨ : IsLocallyFiniteReflectionArrangement Ψ)
    (hz : ∀ ψ ∈ Ψ, ψ p = 0 → ψ x = 0)
    (w : affineWeylGroup Ψ) (hw : w.val p = p) : w.val x = x := by
  obtain ⟨t, ht, -, hf⟩ := short hΨ hz
  have he := affineWeylGroup_le_rootStabilizer Ψ w.property
  have hstable : w.val '' facet Ψ p = facet Ψ p := by rw [image_facet he, hw]
  have hfix := affineWeyl_facet_fixing hΨ (isFacet_facet _ _) w hstable _ hf
  rw [AffineEquiv.apply_lineMap, hw] at hfix
  exact endpoint ht hfix

end Geometry

section Chart
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {v : Valuation k (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData v G)

private def common (t : rationalPoints G) : Set B.Apartment :=
  {z | ∃ a : B.Apartment, t⁻¹ • B.apartmentMap z = B.apartmentMap a}

private theorem aligned (t : rationalPoints G) (hne : (common B t).Nonempty)
    (Z : Subgroup (rationalPoints G))
    (hZ : ∀ Ω : Set B.Apartment, B.sharpFixer Ω ≤ Z)
    {x y : B.Apartment} (hx : IsRegular B.affineRoots x) (hy : IsRegular B.affineRoots y) :
    ∃ (p : B.Apartment) (m : normalizerPoints B.i),
      p ∈ common B t ∧ (∀ ψ ∈ B.affineRoots, ψ p = 0 → ∀ z ∈ common B t, ψ z = 0) ∧
      t * m.val ∈ Z ∧ (∀ z ∈ common B t, (t * m.val) • B.apartmentMap z = B.apartmentMap z) ∧
      Agree B.affineRoots p x (m⁻¹ • y) := by
  have hΨ := B.isLocallyFiniteReflectionArrangement_of_hasOppositeFactorPairs
    B.hasOppositeFactorPairs
  have hconv : ∀ a ∈ common B t, ∀ b ∈ common B t, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      s • (b -ᵥ a) +ᵥ a ∈ common B t := by
    rintro a ⟨u, hu⟩ b ⟨v', hv⟩ s hs hs'
    exact ⟨AffineMap.lineMap u v' s, B.apartment.smul_apartmentMap_lineMap_of_two_eq
      B.isConnectedReductive B.isMaximalSplitTorus t⁻¹ a b u v' hu hv hs hs'⟩
  let : Fintype (relativeRoots B.i) := by
    let := B.isConnectedReductive.smooth
    exact (B.isMaximalSplitTorus.isSplitSubtorus.1.finite_relativeRoots B.i).fintype
  have : FiniteDimensional ℝ (TranslationSpace B.i) := RootTranslationMetric.finiteDimensional B.i
  obtain ⟨p, hp, hz⟩ := exists_maximal_facet_zero hΨ hne hconv
  obtain ⟨a, ha⟩ := show ∃ a, t⁻¹ • B.apartmentMap p = B.apartmentMap a from hp
  obtain ⟨n, hn, hsharp, heq⟩ := B.exists_normalizer_sharp_eq_on_translated_facet
    (isFacet_facet B.affineRoots p) (mem_facet_self _ _) t⁻¹ ha
  rw [inv_inv] at hsharp
  have hnZ := hZ _ hsharp
  have hfix (z : B.Apartment) (h : z ∈ common B t) : n • z = Classical.choose h := by
    obtain ⟨s, hs, hs', hf⟩ := short hΨ (p := p) (x := z) (fun ψ hψ h0 => hz ψ hψ h0 z h)
    have hline := B.apartment.smul_apartmentMap_lineMap_of_two_eq
      B.isConnectedReductive B.isMaximalSplitTorus t⁻¹ p z a _ ha (Classical.choose_spec h)
      hs.le hs'
    have hnline := B.apartmentMap_injective ((heq _ hf).symm.trans hline)
    change B.apartment.normalizerAffineEquiv n (AffineMap.lineMap p z s) = _ at hnline
    rw [AffineEquiv.apply_lineMap, KPApartmentData.normalizerAffineEquiv_apply, hn] at hnline
    exact endpoint hs hnline
  have hny : IsRegular B.affineRoots (n⁻¹ • y) :=
    hy.apply (B.apartment.normalizerAffineEquiv_mem_rootStabilizer n⁻¹)
  obtain ⟨w, hw, hwxy⟩ := align hΨ p hx hny
  obtain ⟨b, hb, hbw⟩ := B.affineWeylGroup_le_map_subgroupOf Z hZ w.property
  refine ⟨p, n * b, hp, hz, ?_, ?_, ?_⟩
  · rw [Subgroup.coe_mul, ← mul_assoc]
    exact Z.mul_mem hnZ hb
  · intro z h
    have hbz : b • z = z := by
      change B.apartment.normalizerAffineEquiv b z = z
      rw [hbw]
      exact weyl_fix hΨ (fun ψ hψ h0 => hz ψ hψ h0 z h) w hw
    rw [mul_smul, B.normalizer_smul_apartmentMap, mul_smul, hbz, hfix z h,
      ← Classical.choose_spec h, smul_inv_smul]
  · rw [mul_inv_rev, mul_smul]
    have hb' : b • p = p := by
      change B.apartment.normalizerAffineEquiv b p = p
      rwa [hbw]
    rw [← hbw] at hwxy
    have hh := hwxy.at_fixed (B.apartment.normalizerAffineEquiv_mem_rootStabilizer b⁻¹)
      (show b⁻¹ • p = p from inv_smul_eq_iff.mpr hb'.symm)
    simpa only [KPApartmentData.normalizerAffineEquiv_apply, inv_smul_smul] using hh

private theorem trivial (m d u : normalizerPoints B.i)
    (e : B.Apartment ≃ᵃ[ℝ] B.Apartment) (he : e ∈ rootStabilizer B.affineRoots)
    (hu : ∀ z : B.Apartment, e (m • z) = u • e z)
    {p x y : B.Apartment} (hx : IsRegular B.affineRoots x)
    (hxe : facetRel B.affineRoots x (e x)) (hye : facetRel B.affineRoots y (d • e y))
    (hxy : Agree B.affineRoots p x (m⁻¹ • y))
    (hz : ∀ ψ ∈ B.affineRoots, ψ p = 0 → ψ (e p) = 0)
    (hp : (m⁻¹ * d * u) • p = p)
    (hw : B.apartment.normalizerAffineEquiv (m⁻¹ * d * u) ∈ affineWeylGroup B.affineRoots) :
    ∀ z : B.Apartment, (m⁻¹ * d * u) • z = z := by
  have hΨ := B.isLocallyFiniteReflectionArrangement_of_hasOppositeFactorPairs
    B.hasOppositeFactorPairs
  let w : affineWeylGroup B.affineRoots := ⟨_, hw⟩
  have hw' : w.val p = p := hp
  have hcomp : facetRel B.affineRoots (m⁻¹ • y) (w.val (e (m⁻¹ • y))) := by
    change facetRel B.affineRoots (m⁻¹ • y) ((m⁻¹ * d * u) • e (m⁻¹ • y))
    rw [mul_smul, ← hu, smul_inv_smul, mul_smul]
    exact (facetRel_apply_iff (B.apartment.normalizerAffineEquiv_mem_rootStabilizer m⁻¹) _ _).2 hye
  have hxy' : Agree B.affineRoots p (e x) (e (m⁻¹ • y)) :=
    fun ψ hψ h0 => hxy _ ((comp_mem_iff he ψ).2 hψ) (hz ψ hψ h0)
  have hwxy := hxy'.at_fixed (affineWeylGroup_le_rootStabilizer _ hw) hw'
  have hsign : Agree B.affineRoots p (e x) (w.val (e x)) := by
    intro ψ hψ h0
    exact (hxe ψ hψ).symm.trans ((hxy ψ hψ h0).trans
      ((hcomp ψ hψ).trans (hwxy ψ hψ h0).symm))
  have hone := rigid hΨ (hx.apply he) w hw' hsign
  intro z
  change w.val z = z
  rw [hone]
  rfl

end Chart

end PrasadTransport

open private extendedAffineHom from Langlands.Geometry.Building.PrasadUnramifiedTransporterStatement
attribute [local instance] extendedAffineHom

open PrasadTransport

set_option maxHeartbeats 2700000 in
/-- The normalizer adjustment preserves all common points and makes the
transporter Galois invariant modulo the zero fixer of the whole apartment. -/
theorem prasadUnramifiedTransporter : PrasadUnramifiedTransporterStatement.{u} := by
  intro F _ _ _ _ G _ B A E t x y hx hy hΓ U hne
  have : Mono B.i.hom.hom.left := mono_of_isMaximalSplitTorus B.isMaximalSplitTorus
  let : MulAction (normalizerPoints B.i) B.Apartment :=
    inferInstanceAs (MulAction (normalizerPoints B.i) B.apartment.Apartment)
  have hcommon (z : B.Apartment) (h : B.apartmentMap z ∈ t • U) : z ∈ common B t := by
    obtain ⟨_, ⟨a, -, rfl⟩, ha⟩ := Set.mem_smul_set.mp h
    exact ⟨a, inv_smul_eq_iff.mpr ha.symm⟩
  have hne' : (common B t).Nonempty := by
    obtain ⟨_, ⟨z, -, rfl⟩, hz⟩ := hne
    exact ⟨z, hcommon z hz⟩
  obtain ⟨p, m, hp, hz, hr, hfix, hxy⟩ := aligned B t hne' E.zeroPoints
    (E.sharpFixer_le_zeroPoints B) hx hy
  have hstable (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) :
      A.apartment σ p ∈ common B t := by
    obtain ⟨d, -, hd, -⟩ := hΓ σ
    obtain ⟨a, ha⟩ := show ∃ a, t⁻¹ • B.apartmentMap p = B.apartmentMap a from hp
    have h := congrArg (A.action σ) ha
    rw [A.action_smul σ t⁻¹, A.action_apartmentMap σ p, A.action_apartmentMap σ a, map_inv] at h
    refine ⟨B.apartment.normalizerAffineEquiv d (A.apartment σ a), ?_⟩
    rw [KPApartmentData.normalizerAffineEquiv_apply, ← B.normalizer_smul_apartmentMap,
      hd, mul_smul, ← h, smul_inv_smul]
  refine ⟨t * m.val, hr, ?_, ?_, ?_⟩
  · rw [inv_mul_cancel_left]
    exact m.property
  · apply B.apartment.mem_pointwiseFixer.mpr
    rintro _ ⟨⟨z, -, rfl⟩, ht⟩
    exact hfix z (hcommon z ht)
  intro σ
  obtain ⟨d, e, hd, he, heq, hxe, hye⟩ := hΓ σ
  let u : normalizerPoints B.i :=
    ⟨rationalConjugate F (inertiaFixedField F) G σ m.val, A.normalizer_mem σ m⟩
  have hu (z : B.Apartment) : e (m • z) = u • e z := by
    rw [heq, heq, A.normalizer_smul]
  have hδ : (t * m.val)⁻¹ * rationalConjugate F (inertiaFixedField F) G σ (t * m.val) =
      (m⁻¹ * d * u).val := by
    rw [map_mul, mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hd]
    simp only [mul_assoc, u]
  have hzero := E.zeroPoints.mul_mem (E.zeroPoints.inv_mem hr)
    (UnramifiedZeroDatum.rationalConjugate_mem_zeroPoints F G E σ hr)
  rw [hδ] at hzero ⊢
  have hw := E.normalizer_mem_affineWeylGroup_of_mem_zeroPoints B
    MaximalUnramified.simplyConnectedNormalizerAffineWeyl (m⁻¹ * d * u) hzero
  have hδp : (m⁻¹ * d * u) • p = p := by
    apply B.apartmentMap_injective
    have h := congrArg (A.action σ) (hfix _ (hstable σ⁻¹))
    have heσ : A.apartment σ (A.apartment σ⁻¹ p) = p := by
      rw [map_inv]
      exact Equiv.apply_symm_apply (A.apartment σ) p
    rw [A.action_smul, A.action_apartmentMap, heσ] at h
    rw [← B.normalizer_smul_apartmentMap, ← hδ, mul_smul, h, inv_smul_eq_iff, hfix p hp]
  have hef : e p ∈ common B t := by rw [heq]; exact hstable σ
  have htriv := PrasadTransport.trivial B m d u e he hu hx hxe hye hxy
    (fun ψ hψ h0 => hz ψ hψ h0 _ hef) hδp hw
  refine ⟨hzero, B.apartment.mem_pointwiseFixer.mpr ?_⟩
  rintro _ ⟨z, -, rfl⟩
  rw [B.normalizer_smul_apartmentMap, htriv]

end Langlands.Geometry.Building
