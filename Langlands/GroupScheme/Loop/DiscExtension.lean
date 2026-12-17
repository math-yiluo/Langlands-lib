import Langlands.GroupScheme.Loop.Framed
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Extension of punctured disc points of quasi-affine schemes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k} {X : Scheme.{u}}

/-- Extension of a punctured point to the disc after changing the coefficient algebra. -/
def DiscExtension (x : (puncturedSpec A).left ⟶ X) (f : A ⟶ B) : Prop :=
  ∃ y : (discSpec B).left ⟶ X, (puncture B).left ≫ y = (puncturedSpecMap f).left ≫ x

namespace DiscExtension

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {R : CommRingCat.{u}} (φ : R →+* LaurentSeries A)

private def poles : Ideal A :=
  Ideal.span {a | ∃ (r : R) (n : ℤ), n < 0 ∧ (φ r).coeff n = a}

private theorem lift_iff (f : A ⟶ B) :
    (∃ ψ : R →+* PowerSeries B, ∀ r, (ψ r : LaurentSeries B) = laurentMap f (φ r)) ↔
      poles φ ≤ RingHom.ker f.hom := by
  rw [poles, Ideal.span_le]
  constructor
  · rintro ⟨ψ, hψ⟩ a ⟨r, n, hn, rfl⟩
    change f.hom ((φ r).coeff n) = 0
    rw [← laurentMap_coeff, ← hψ r, PowerSeries.coeff_coe, ite_eq_left hn]
  · intro h
    let j := algebraMap (PowerSeries B) (LaurentSeries B)
    have hj : Function.Injective j := HahnSeries.ofPowerSeries_injective
    have hr (r : R) : laurentMap f (φ r) ∈ j.range := by
      refine ⟨PowerSeries.mk (fun n => f.hom ((φ r).coeff (n : ℤ))), ?_⟩
      change ((PowerSeries.mk _ : PowerSeries B) : LaurentSeries B) = _
      ext n
      rw [PowerSeries.coeff_coe, PowerSeries.coeff_mk, laurentMap_coeff]
      split
      · rename_i hn
        exact (show f.hom ((φ r).coeff n) = 0 from h ⟨r, n, hn, rfl⟩).symm
      · rename_i hn
        rw [Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt hn)]
    let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hj)
    let ψ := ((laurentMap f).comp φ).codRestrict j.range hr
    refine ⟨e.symm.toRingHom.comp ψ, fun r => ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply (ψ r))

private theorem span_top_iff (s : Set (PowerSeries B)) :
    Ideal.span s = ⊤ ↔ Ideal.span (PowerSeries.constantCoeff '' s) = ⊤ := by
  rw [← Ideal.map_span]
  constructor
  · intro h
    rw [h, Ideal.map_top]
  · intro h
    obtain ⟨x, hx, he⟩ := (Ideal.mem_map_iff_of_surjective _ PowerSeries.constantCoeff_surj).mp
      (show (1 : B) ∈ (Ideal.span s).map PowerSeries.constantCoeff by rw [h]; trivial)
    exact Ideal.eq_top_of_isUnit_mem _ hx (PowerSeries.isUnit_iff_constantCoeff.mpr
      (he.symm ▸ isUnit_one))

private theorem range_iff (f : A ⟶ B) (ψ : R →+* PowerSeries B)
    (hψ : ∀ r, (ψ r : LaurentSeries B) = laurentMap f (φ r)) (s : Set R) :
    Set.range (Spec.map (CommRingCat.ofHom ψ)) ⊆ (PrimeSpectrum.zeroLocus s)ᶜ ↔
      Ideal.span (f.hom '' ((fun r => (φ r).coeff 0) '' s)) = ⊤ := by
  have he : f.hom '' ((fun r => (φ r).coeff 0) '' s) =
      PowerSeries.constantCoeff '' (ψ '' s) := by
    rw [Set.image_image, Set.image_image]
    congr 1
    funext r
    rw [← laurentMap_coeff, ← hψ r, PowerSeries.coeff_coe]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  change Set.range (PrimeSpectrum.comap ψ) ⊆ _ ↔ _
  rw [he, ← span_top_iff, ← PrimeSpectrum.zeroLocus_empty_iff_eq_top,
    PrimeSpectrum.zeroLocus_span, ← PrimeSpectrum.preimage_comap_zeroLocus]
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h x => h ⟨x, rfl⟩, fun h _ ⟨x, hx⟩ => hx ▸ h x⟩

private theorem restriction_eq_iff (f : A ⟶ B) (ψ : R →+* PowerSeries B) :
    (puncture B).left ≫ Spec.map (CommRingCat.ofHom ψ) =
      (puncturedSpecMap f).left ≫ Spec.map (CommRingCat.ofHom φ) ↔
    ∀ r, (ψ r : LaurentSeries B) = laurentMap f (φ r) := by
  change Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries B) (LaurentSeries B))) ≫ _ =
    Spec.map (CommRingCat.ofHom (laurentMap f)) ≫ _ ↔ _
  erw [← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff]
  exact ⟨fun h r => ConcreteCategory.congr_hom h r, fun h => CommRingCat.hom_ext (RingHom.ext h)⟩

variable (x : (puncturedSpec A).left ⟶ X)

/-- For affine targets the extension condition is closed on coefficient algebras. -/
theorem affine [IsAffine X] : ∃ I : Ideal A, ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
    DiscExtension x f ↔ I ≤ RingHom.ker f.hom := by
  let φ : Γ(X, ⊤) →+* LaurentSeries A := (Spec.preimage (x ≫ X.isoSpec.hom)).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = x ≫ X.isoSpec.hom := Spec.map_preimage _
  refine ⟨poles φ, fun B f => ?_⟩
  rw [← lift_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(Spec.preimage (y ≫ X.isoSpec.hom)).hom, (restriction_eq_iff φ f _).mp ?_⟩
    erw [CommRingCat.ofHom_hom, Spec.map_preimage, hφ, ← Category.assoc, hy, Category.assoc]
  · rintro ⟨ψ, hψ⟩
    refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ X.isoSpec.inv, ?_⟩
    erw [← Category.assoc, (restriction_eq_iff φ f ψ).mpr hψ, hφ, Category.assoc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- For quasi-affine targets the extension condition is locally closed. -/
theorem quasiAffine [X.IsQuasiAffine] : ∃ (I : Ideal A) (s : Set A),
    ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B), DiscExtension x f ↔
      I ≤ RingHom.ker f.hom ∧ Ideal.span (f.hom '' s) = ⊤ := by
  let φ : Γ(X, ⊤) →+* LaurentSeries A := (Spec.preimage (x ≫ X.toSpecΓ)).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = x ≫ X.toSpecΓ := Spec.map_preimage _
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp
    (IsOpenImmersion.isOpen_range X.toSpecΓ).isClosed_compl
  have he : Set.range X.toSpecΓ = (PrimeSpectrum.zeroLocus s)ᶜ := by erw [← hs, compl_compl]
  refine ⟨poles φ, (fun r => (φ r).coeff 0) '' s, fun B f => ?_⟩
  rw [← lift_iff]
  constructor
  · rintro ⟨y, hy⟩
    let ψ : Γ(X, ⊤) →+* PowerSeries B := (Spec.preimage (y ≫ X.toSpecΓ)).hom
    have e : Spec.map (CommRingCat.ofHom ψ) = y ≫ X.toSpecΓ := Spec.map_preimage _
    have hψ := (restriction_eq_iff φ f ψ).mp (by erw [e, hφ, ← Category.assoc, hy, Category.assoc])
    refine ⟨⟨ψ, hψ⟩, (range_iff φ f ψ hψ s).mp ?_⟩
    erw [e, ← he]
    rintro _ ⟨p, rfl⟩
    exact ⟨y p, rfl⟩
  · rintro ⟨⟨ψ, hψ⟩, hs'⟩
    have hr := (range_iff φ f ψ hψ s).mpr hs'
    erw [← he] at hr
    refine ⟨IsOpenImmersion.lift _ _ hr, (cancel_mono X.toSpecΓ).mp ?_⟩
    erw [Category.assoc, IsOpenImmersion.lift_fac, (restriction_eq_iff φ f ψ).mpr hψ, hφ,
      Category.assoc]

end DiscExtension
end Langlands.GroupScheme.Loop
