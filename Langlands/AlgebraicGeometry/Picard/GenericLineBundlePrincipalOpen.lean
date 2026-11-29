import Langlands.AlgebraicGeometry.NoetherianApproximation.LineBundleIsoSubalgebraDescentProof
import Langlands.AlgebraicGeometry.Picard.LineBundlePullback
import Mathlib.AlgebraicGeometry.FunctionField

/-! # Spreading a line-bundle comparison from a fraction field -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard

open Langlands.AlgebraicGeometry.NoetherianApproximation

private theorem exists_algHom_away_of_fg {R K : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (T : Subalgebra R K) (hT : T.FG) :
    ∃ d : R, d ≠ 0 ∧ Nonempty (T →ₐ[R] Localization.Away d) := by
  classical
  obtain ⟨S, hS⟩ := hT
  choose v hv using fun c : K ↦ IsLocalization.surj (nonZeroDivisors R) c
  let d : R := ∏ c ∈ S, ((v c).2 : R)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ ↦ nonZeroDivisors.coe_ne_zero (v c).2
  have hu : IsUnit ((Algebra.ofId R K) d) :=
    (isUnit_iff_ne_zero.mpr fun h ↦ hd (IsFractionRing.injective R K (h.trans (map_zero _).symm)))
  let i : Localization.Away d →ₐ[R] K :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away d) d hu
  have hi : Function.Injective i := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d) i.toRingHom).2
    intro a b
    change algebraMap R (Localization.Away d) a = algebraMap R (Localization.Away d) b ↔
      i (algebraMap R (Localization.Away d) a) = i (algebraMap R (Localization.Away d) b)
    rw [i.commutes, i.commutes]
    constructor
    · intro e
      simpa only [AlgHom.commutes] using congrArg i e
    · intro e
      rw [IsFractionRing.injective R K e]
  have hle : T ≤ i.range := by
    rw [← hS]
    apply Algebra.adjoin_le
    intro c hc
    let a := (v c).1
    let b := (v c).2
    have hb : (b : R) ∣ d := Finset.dvd_prod_of_mem (fun z ↦ ((v z).2 : R)) hc
    obtain ⟨w, hw⟩ := IsLocalization.Away.isUnit_of_dvd (S := Localization.Away d) d hb
    refine ⟨algebraMap R (Localization.Away d) a * (↑w⁻¹ : Localization.Away d), ?_⟩
    have hmul : c * algebraMap R K b = algebraMap R K a := hv c
    apply mul_right_cancel₀ (show algebraMap R K b ≠ 0 from
      fun h ↦ nonZeroDivisors.coe_ne_zero b (IsFractionRing.injective R K (h.trans (map_zero _).symm)))
    change i (algebraMap R (Localization.Away d) a * (↑w⁻¹ : Localization.Away d)) *
      algebraMap R K b = c * algebraMap R K b
    rw [map_mul, i.commutes, hmul, mul_assoc, ← i.commutes (b : R),
      ← map_mul, ← hw, Units.inv_mul, map_one, mul_one]
  exact ⟨d, hd, ⟨(AlgEquiv.ofInjective i hi).symm.toAlgHom.comp (Subalgebra.inclusion hle)⟩⟩

/-- Two line bundles on a quasi-compact quasi-separated scheme over a domain that agree
over a fraction field already agree over the inverse image of a nonempty principal open. -/
theorem exists_basicOpen_iso_of_fractionField_iso {R K : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of R)) [QuasiCompact q] [QuasiSeparated q]
    (L M : LineBundle Y)
    (h : Nonempty (((LineBundle.pullback
      (pullback.fst q (Spec.algebraMap R K))).obj L).obj ≅
      ((LineBundle.pullback (pullback.fst q (Spec.algebraMap R K))).obj M).obj)) :
    ∃ d : R, d ≠ 0 ∧
      let W : Y.Opens := q ⁻¹ᵁ PrimeSpectrum.basicOpen d
      Nonempty (((LineBundle.pullback W.ι).obj L).obj ≅ ((LineBundle.pullback W.ι).obj M).obj) := by
  let k := Spec.algebraMap R K
  obtain ⟨T, hT, _, hiso⟩ := lineBundleIsoSubalgebraDescent q L.obj M.obj L.property M.property
    (pullback.fst q k) (pullback.snd q k) (IsPullback.of_hasPullback q k) h (∅ : Finset K)
  obtain ⟨d, hd, ⟨i⟩⟩ := exists_algHom_away_of_fg T hT
  let j := Spec.algebraMap R T
  have e := hiso (pullback.fst q j) (pullback.snd q j) (IsPullback.of_hasPullback q j)
  let U : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen d
  let W := q ⁻¹ᵁ U
  let kU := (basicOpenIsoSpecAway (R := CommRingCat.of R) d).hom ≫
    Spec.map (CommRingCat.ofHom i.toRingHom)
  have hkU : kU ≫ j = U.ι := by
    dsimp only [kU, j]
    rw [Category.assoc, ← Spec.map_comp]
    have eq : CommRingCat.ofHom (algebraMap R T) ≫ CommRingCat.ofHom i.toRingHom =
        CommRingCat.ofHom (algebraMap R (Localization.Away d)) :=
      CommRingCat.hom_ext (RingHom.ext i.commutes)
    rw [eq, basicOpenIsoSpecAway_hom_SpecMap]
  let f := pullback.lift W.ι ((q ∣_ U) ≫ kU) (by
    rw [Category.assoc, hkU, morphismRestrict_ι])
  exact ⟨d, hd, nonempty_iso_pullback_of_fac f (pullback.lift_fst _ _ _) e⟩

/-- In the trivial-bundle case the inverse image is itself a principal open on `Y`. -/
def GenericLineBundlePrincipalOpenStatement : Prop :=
  ∀ {R K : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of R)) [QuasiCompact q] [QuasiSeparated q] (L : LineBundle Y),
    Nonempty (((LineBundle.pullback (pullback.fst q (Spec.algebraMap R K))).obj L).obj ≅
      SheafOfModules.unit (pullback q (Spec.algebraMap R K)).ringCatSheaf) →
    ∃ f : Γ(Y, ⊤), (∀ y : Y, q y = genericPoint (Spec (CommRingCat.of R)) → y ∈ Y.basicOpen f) ∧
      Nonempty (((LineBundle.pullback (Y.basicOpen f).ι).obj L).obj ≅
        SheafOfModules.unit (Y.basicOpen f).toScheme.ringCatSheaf)

theorem exists_principalOpen_trivial_of_fractionField_trivial :
    GenericLineBundlePrincipalOpenStatement.{u} := by
  intro R K _ _ _ _ _ Y q _ _ L h
  let P := pullback q (Spec.algebraMap R K)
  let p := pullback.fst q (Spec.algebraMap R K)
  obtain ⟨d, hd, he⟩ := exists_basicOpen_iso_of_fractionField_iso q L (LineBundle.trivial Y)
    ⟨h.some ≪≫ ((LineBundle.forget P).mapIso (LineBundle.pullbackTrivialIso p)).symm⟩
  let f := q.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv d)
  have hW : Y.basicOpen f = q ⁻¹ᵁ PrimeSpectrum.basicOpen d := by
    rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
  refine ⟨f, ?_, ?_⟩
  · intro y hy
    rw [hW]
    change q y ∈ PrimeSpectrum.basicOpen d
    rwa [hy, genericPoint_eq_bot_of_affine, PrimeSpectrum.mem_basicOpen]
  · rw [hW]
    exact ⟨he.some ≪≫ (LineBundle.forget _).mapIso
      (LineBundle.pullbackTrivialIso (q ⁻¹ᵁ PrimeSpectrum.basicOpen d).ι)⟩

end Langlands.AlgebraicGeometry.Picard
