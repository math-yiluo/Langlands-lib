import Langlands.Cohomology.EtaleSmoothProperInertia.StrictlyLocalPullback
import Langlands.Cohomology.EtaleSmoothProperInertia.LiftLocallyConstant
import Langlands.Cohomology.EtaleSmoothProperInertia.FixedEndomorphism
import Langlands.Cohomology.EtaleFiniteness.LocallyConstantInverseImage
import Langlands.Geometry.EtaleInverseImageLinear

/-!
# Automorphisms of a geometric fibre that extend over a strictly henselian base
-/

noncomputable section

universe u wS wR

open CategoryTheory Limits AlgebraicGeometry
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
  EtaleCoefficientUniverseLift

set_option autoImplicit false

namespace Langlands.Cohomology.EtaleSmoothProperInertia

/-- **Automorphisms over a strictly henselian base act trivially.** Let `f : 𝒳 ⟶ Spec O` be
smooth and proper, and let `O ⟶ A ⟶ Ω` be ring maps with `A` strictly henselian local and `Ω`
separably closed. Let `X̄ = 𝒳 ×_O Ω` (a pullback square with projections `π`, `s̄`) and `g` an
endomorphism of `X̄` over `𝒳` lying over a ring endomorphism `σ` of `Ω` that fixes the image of
`A`. Let `𝓜` be a finite locally constant étale sheaf of `R`-modules on `𝒳` killed by an integer
`N ≠ 0` invertible in `O`. Then pullback along `g` with the canonical coefficient map
`g⁻¹ π⁻¹ 𝓜 ≅ π⁻¹ 𝓜` is the identity of `H^q(X̄, π⁻¹ 𝓜)` in every degree.

The point is that `g` fixes the map `p : X̄ ⟶ 𝒳 ×_O A`, and every class of `X̄` comes from
`𝒳 ×_O A` by smooth proper specialization over the strictly henselian ring `A`. -/
theorem cohomologyPullbackWithCoefficients_eq_id_of_strictlyHenselian
    {O A Ω : Type u} [CommRing O] [CommRing A] [IsStrictlyHenselianLocalRing A] [Field Ω]
    [IsSepClosed Ω] (φ : O →+* A) (ι : A →+* Ω) {𝒳 Xb : Scheme.{u}} (f : 𝒳 ⟶ Spec (.of O))
    [Smooth f] [IsProper f] (π : Xb ⟶ 𝒳) (sbar : Xb ⟶ Spec (.of Ω))
    (sq : IsPullback π sbar f (Spec.map (CommRingCat.ofHom (ι.comp φ))))
    (g : Xb ⟶ Xb) (hgπ : g ≫ π = π) (σ : Ω →+* Ω)
    (hgs : g ≫ sbar = sbar ≫ Spec.map (CommRingCat.ofHom σ)) (hσ : σ.comp ι = ι)
    (R : Type u) [CommRing R] (𝓜 : ModuleSheaf 𝒳 R) (N : ℕ) (hN₀ : N ≠ 0)
    (hNO : IsUnit (N : O)) (h𝓜 : IsFiniteLocallyConstantEtaleSheaf 𝓜) (hN : N • 𝟙 𝓜 = 0)
    [HasDerivedCategory.{wS} (ModuleSheaf Xb R)] [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
    (q : ℕ) :
    cohomologyPullbackWithCoefficients g R q
      ((projectionInverseImageIso R π π g hgπ).hom.app 𝓜) = 𝟙 _ := by
  let pr : pullback f (Spec.map (CommRingCat.ofHom φ)) ⟶ 𝒳 := pullback.fst _ _
  let πA : pullback f (Spec.map (CommRingCat.ofHom φ)) ⟶ Spec (.of A) := pullback.snd _ _
  let t : Spec (.of Ω) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom ι)
  have ht : t ≫ Spec.map (CommRingCat.ofHom φ) = Spec.map (CommRingCat.ofHom (ι.comp φ)) := by
    rw [← Spec.map_comp]
    rfl
  let p : Xb ⟶ pullback f (Spec.map (CommRingCat.ofHom φ)) :=
    pullback.lift π (sbar ≫ t) (by rw [sq.w, Category.assoc, ht])
  have hpr : p ≫ pr = π := pullback.lift_fst _ _ _
  have hpA : p ≫ πA = sbar ≫ t := pullback.lift_snd _ _ _
  have sqA : IsPullback sbar p t πA := by
    have big : IsPullback (p ≫ pr) sbar f (t ≫ Spec.map (CommRingCat.ofHom φ)) := by
      rw [hpr, ht]
      exact sq
    exact (IsPullback.of_right big hpA (IsPullback.of_hasPullback _ _)).flip
  have hgp : g ≫ p = p := by
    apply pullback.hom_ext
    · change (g ≫ p) ≫ pr = p ≫ pr
      rw [Category.assoc, hpr, hgπ]
    · change (g ≫ p) ≫ πA = p ≫ πA
      rw [Category.assoc, hpA, reassoc_of% hgs]
      change sbar ≫ Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom ι) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hσ]
  have : Smooth πA := by
    change Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom φ)))
    infer_instance
  have : IsProper πA := by
    change IsProper (pullback.snd f (Spec.map (CommRingCat.ofHom φ)))
    infer_instance
  have hNA : IsUnit (N : Γ(Spec (.of A), ⊤)) := by
    have h := (hNO.map φ).map (Scheme.ΓSpecIso (.of A)).inv.hom
    simpa only [map_natCast] using h
  have hNY : N • 𝟙 ((inverseImage pr R).obj 𝓜) = 0 := by
    have h := congrArg (fun a => (inverseImage pr R).map a) hN
    simpa only [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] using h
  have hlc := isSetFLC_sheafLift R ((inverseImage pr R).obj 𝓜) (h𝓜.inverseImage pr)
  let := HasDerivedCategory.standard (ModuleSheaf (pullback f (Spec.map (CommRingCat.ofHom φ))) R)
  exact cohomologyPullbackWithCoefficients_eq_id_of_surjective R g p pr π hgp hpr hgπ 𝓜 q
    (bijective_cohomologyPullback_app_of_smooth_of_isProper A πA sqA N hN₀ hNA R _ hNY hlc q).2

end Langlands.Cohomology.EtaleSmoothProperInertia
