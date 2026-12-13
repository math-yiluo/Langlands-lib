import Langlands.BaseChange.Unitary.SimilitudeCyclicGrading
import Langlands.BaseChange.Unitary.PrincipalSeriesLeviProducts
import Langlands.BaseChange.Unitary.SimilitudeLeviDecomposition

/-! # Restriction of spherical integrals to Levi subgroups

See `PrincipalSeriesLeviIntegrals.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open Langlands.Group.RelativeWeyl MeasureTheory PrincipalSeries PrincipalSeries.BorelData

attribute [local instance] subgroupMeasurableSpace

universe u

namespace PrincipalSeries.BorelData.BorelEmbedding

variable {L G : Type u} [Group L] [TopologicalSpace L] [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace L] [NonarchimedeanGroup L]
  {BL : BorelData L} {B : BorelData G} (e : BL.BorelEmbedding B)
  (hK : ∀ t : B.borel.M, (t : G) ∈ B.level.subgroup →
    (e.torusEquiv.symm t : L) ∈ BL.level.subgroup)

/-- The extension of a Levi character with a correction for normalized induction. -/
def liftCharacter (χ : BL.UnramifiedCharacter) : B.UnramifiedCharacter where
  toMonoidHom := (χ.toMonoidHom * e.halfModulusRatio⁻¹).comp e.torusEquiv.symm.toMonoidHom
  trivial_on_level := by
    intro t ht
    have hl := hK t ht
    have ha : B.borel.halfModulus t = 1 :=
      ClosedSemidirect.halfModulus_eq_one_of_mem_compactOpen B.level.openSubgroup B.level.isCompact ht
    have hb : BL.borel.halfModulus (e.torusEquiv.symm t) = 1 :=
      ClosedSemidirect.halfModulus_eq_one_of_mem_compactOpen BL.level.openSubgroup
        BL.level.isCompact hl
    have hc : χ.toMonoidHom (e.torusEquiv.symm t) = 1 := χ.trivial_on_level hl
    rw [MonoidHom.mem_ker]
    simp only [halfModulusRatio, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, ha, hb, hc, inv_one, mul_one]

theorem sphericalCharacter_liftCharacter (χ : BL.UnramifiedCharacter) (t : BL.borel.M) :
    sphericalCharacter (e.liftCharacter hK χ) (e.torusEquiv t) = sphericalCharacter χ t := by
  simp only [sphericalCharacter, liftCharacter, halfModulusRatio, MonoidHom.mul_apply,
    MonoidHom.comp_apply, MonoidHom.inv_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  rw [mul_inv_rev, inv_inv, ← mul_assoc, ← mul_assoc, mul_comm (B.borel.halfModulus _),
    mul_assoc, mul_assoc, mul_left_comm (B.borel.halfModulus _), mul_inv_cancel, mul_one, mul_comm]

theorem iwasawaFunction_liftCharacter (hG : B.IsIwasawa) (hL : BL.IsIwasawa)
    (χ : BL.UnramifiedCharacter) (g : L) :
    hG.iwasawaFunction (sphericalCharacter (e.liftCharacter hK χ)) (e.hom g) =
      hL.iwasawaFunction (sphericalCharacter χ) g := by
  let p := hL.iwasawaBorel g
  let u := (BL.borel.decomposition p).1
  let t := (BL.borel.decomposition p).2
  let q := B.borel.combine ⟨e.hom u, e.map_unipotent _ u.property⟩ (e.torusEquiv t)
  have he : (q : G) = e.hom g * e.hom (hL.iwasawaLevel g) := by
    rw [show (q : G) = _ from B.borel.combine_val _ _, e.torusEquiv_apply, ← map_mul]
    rw [show (u : L) * (t : L) = (p : L) from BL.borel.decomposition_val p]
    exact map_mul e.hom g (hL.iwasawaLevel g)
  have heq : e.hom g = (q : G) * (e.hom (hL.iwasawaLevel g))⁻¹ := by
    rw [he, mul_inv_cancel_right]
  rw [heq, hG.iwasawaFunction_eq _ (fun _ hm => sphericalCharacter_eq_one _ hm) q
    (B.level.subgroup.inv_mem (e.map_level _ (hL.iwasawaLevel_mem g)))]
  unfold q
  rw [B.borel.projection_combine, e.sphericalCharacter_liftCharacter]
  unfold IsIwasawa.iwasawaFunction
  rw [BL.borel.projection_apply]

variable (hR : ∀ (w : BL.W) (t : BL.borel.M),
    e.halfModulusRatio (torusAction _ w t) = e.halfModulusRatio t)

include hR in
theorem translate_liftCharacter {x : B.WeylRepresentative} {y : BL.WeylRepresentative}
    (hw : e.weylMap y.classOf = x.classOf) (χ : BL.UnramifiedCharacter) :
    x.translate (e.liftCharacter hK χ) = e.liftCharacter hK (y.translate χ) := by
  apply UnramifiedCharacter.ext'
  apply MonoidHom.ext
  intro t
  obtain ⟨t, rfl⟩ := e.torusEquiv.surjective t
  change (e.liftCharacter hK χ).toMonoidHom (torusAction _ x.classOf⁻¹ (e.torusEquiv t)) = _
  rw [← hw, ← map_inv, ← e.torusEquiv_torusAction]
  simp only [liftCharacter, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, hR]
  rfl

include hR in
theorem hasSphericalIntegral_of_liftCharacter (hG : B.IsIwasawa) (hL : BL.IsIwasawa)
    {x : B.WeylRepresentative} {y : BL.WeylRepresentative}
    (hw : e.weylMap y.classOf = x.classOf) (hx : e.hom y.element = (x.element : G))
    (E : BL.intertwiningRadical y ≃ₜ* B.intertwiningRadical x)
    (hE : ∀ u, (E u : G) = e.hom u) (hm : MeasurePreserving E (radicalHaar y) (radicalHaar x))
    (χ : BL.UnramifiedCharacter) {c : ℂ}
    (hi : hG.HasSphericalIntegral x (e.liftCharacter hK χ) c) : hL.HasSphericalIntegral y χ c := by
  intro g
  have h := hi (e.hom g)
  have hemb : MeasurableEmbedding E := E.toHomeomorph.measurableEmbedding
  rw [← hm.map_eq, hemb.integrable_map_iff, hemb.integral_map,
    e.translate_liftCharacter hK hR hw, e.iwasawaFunction_liftCharacter hK hG hL] at h
  simp only [Function.comp_def, hE, ← hx, ← map_inv, ← map_mul,
    e.iwasawaFunction_liftCharacter hK hG hL] at h
  exact h

end PrincipalSeries.BorelData.BorelEmbedding

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n) (P : StandardLeviShape C.unitary)

/-- The embedding of the Levi Borel datum into the ambient Borel datum. -/
abbrev leviBorelEmbedding : (C.standardLeviPrincipalSeriesBorel P).BorelEmbedding
    C.principalSeriesBorel :=
  C.principalSeriesBorel.restrictEmbedding (C.standardLevi P) (C.isClosed_standardLevi P)
    (C.torus_le_standardLevi P)

/-- The ambient character giving the prescribed normalized spherical function on the Levi. -/
def leviLiftCharacter (χ : (C.standardLeviPrincipalSeriesBorel P).UnramifiedCharacter) :
    C.principalSeriesBorel.UnramifiedCharacter :=
  (C.leviBorelEmbedding P).liftCharacter (fun _ ht => ht) χ

theorem levi_hasSphericalIntegral (h2 : IsUnit (2 : S))
    {σ : C.unitary.W → Equiv.Perm (Fin n)} (hσ : C.IsMirrorFamily σ)
    (hP : ∀ w i, (P.blocks w).coordinateBlock (σ w i) = (P.blocks w).coordinateBlock i)
    (χ : (C.standardLeviPrincipalSeriesBorel P).UnramifiedCharacter) {c : ℂ}
    (hi : (C.principalSeriesBorel_isIwasawa h2).HasSphericalIntegral (C.permRepresentative hσ)
      (C.leviLiftCharacter P χ) c) :
    (C.standardLeviPrincipalSeriesBorel_isIwasawa h2 P).HasSphericalIntegral
      (C.leviPermRepresentative h2 P hσ hP) χ c :=
  (C.leviBorelEmbedding P).hasSphericalIntegral_of_liftCharacter (fun _ ht => ht)
    (C.standardLevi_halfModulusRatio_torusAction P h2) (C.principalSeriesBorel_isIwasawa h2)
    (C.standardLeviPrincipalSeriesBorel_isIwasawa h2 P) (x := C.permRepresentative hσ)
    (y := C.leviPermRepresentative h2 P hσ hP) rfl rfl (leviRadicalEquiv P hσ hP h2)
    (fun _ => rfl) (measurePreserving_leviRadicalEquiv P hσ hP h2) χ hi

end SimilitudeModel

end Langlands.BaseChange.Unitary
