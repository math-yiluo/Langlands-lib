import Langlands.AbelianScheme.RegularModel.AdicLineBundleTriviality
import Langlands.AbelianScheme.RegularModel.NilpotentGlobalUnits
import Langlands.AbelianScheme.RegularModel.NilpotentPicardTorsion
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import WeilConjectures.AlgebraicGeometry.Curve.ReductionNilradicalNilpotence
import WeilConjectures.AlgebraicGeometry.ReductionUniversalHomeomorphism

/-! # Picard torsion for a proper scheme over a noetherian local ring -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules Langlands.AlgebraicGeometry.Modules.DerivedSections
open Langlands.AlgebraicGeometry.Picard Langlands.SchemeModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.RegularModel

private lemma isNilpotent_ker_of_surjective {X Y : Scheme.{u}} [IsNoetherian X]
    (j : Y ⟶ X) [IsClosedImmersion j] [Surjective j] : IsNilpotent j.ker := by
  have htop : ⊤ ≤ j.ker.support := by
    change Set.univ ⊆ (j.ker.support : Set X)
    rw [j.support_ker, Set.range_eq_univ.mpr j.surjective, closure_univ]
  have hle : j.ker ≤ X.nilradical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_top]
    exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp htop
  obtain ⟨e, he⟩ := Scheme.exists_nilradical_pow_succ_eq_bot X
  have hpow : j.ker ^ (e + 1) ≤ X.nilradical ^ (e + 1) :=
    fun U => Ideal.pow_right_mono (hle U) (e + 1)
  exact ⟨e + 1, le_bot_iff.mp (he ▸ hpow)⟩

private lemma surjective_factor_power {R : CommRingCat.{u}} (I : Ideal R) {n : ℕ}
    (hn : 0 < n) :
    Surjective (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_self
      (I := I) hn.ne')))) := by
  let h : I ^ n ≤ I := Ideal.pow_le_self hn.ne'
  let q := Ideal.Quotient.factor h
  have hq : (RingHom.ker q) ^ n = ⊥ := by
    change (RingHom.ker (Ideal.Quotient.factor h)) ^ n = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self]
  constructor
  change Function.Surjective (PrimeSpectrum.comap q)
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _
    (Ideal.Quotient.factor_surjective h), PrimeSpectrum.zeroLocus_eq_univ_iff]
  intro a ha
  exact mem_nilradical.mpr ⟨n, Ideal.mem_bot.mp (hq ▸ Ideal.pow_mem_pow ha n)⟩

private lemma isNoetherian_of_isProper {S W : Scheme.{u}} (b : W ⟶ S) [IsProper b]
    [IsNoetherian S] : IsNoetherian W := by
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace b
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian b
  exact ⟨⟩

private lemma isSeparated_of_isProper {S W : Scheme.{u}} (b : W ⟶ S) [IsProper b]
    [S.IsSeparated] : W.IsSeparated :=
  ⟨by
    rw [← terminal.comp_from b]
    infer_instance⟩

section Transition

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R)

private lemma isClosedImmersion_quotientBaseChangeTransition {J I : Ideal R} (h : J ≤ I) :
    IsClosedImmersion (quotientBaseChangeTransition f h) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_quotientBaseChangeTransition f h).flip
    (IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective h))

private lemma surjective_quotientBaseChangeTransition (I : Ideal R) {n : ℕ} (hn : 0 < n) :
    Surjective (quotientBaseChangeTransition f (Ideal.pow_le_self (I := I) hn.ne')) :=
  MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_quotientBaseChangeTransition f _).flip (surjective_factor_power I hn)

end Transition

/-- On a reduced proper scheme over the residue field, either the residue characteristic is
a prime `p` prime to `h` and kills global functions, or the residue characteristic is zero
and global units lift along a nilpotent closed immersion. -/
private lemma unit_kernel_case {R B : Type u} [CommRing R] [IsLocalRing R] [CommRing B]
    {h : ℕ} (hh : (h : IsLocalRing.ResidueField R) ≠ 0)
    {Y W : Scheme.{u}} [W.IsSeparated] [IsReduced Y] (j : Y ⟶ W) [IsClosedImmersion j]
    (hnil : IsNilpotent j.ker) (b : W ⟶ Spec (.of B))
    (y : Y ⟶ Spec (.of (IsLocalRing.ResidueField R))) [IsProper y]
    (q : B →+* IsLocalRing.ResidueField R) (hq : Function.Surjective q)
    (w : j ≫ b = y ≫ Spec.map (CommRingCat.ofHom q)) :
    (∃ p : ℕ, h.Coprime p ∧ (p : Γ(Y, ⊤)) = 0) ∨
      Function.Surjective (Units.map j.appTop.hom.toMonoidHom) := by
  by_cases hchar : ringChar (IsLocalRing.ResidueField R) = 0
  · right
    have : CharZero (IsLocalRing.ResidueField R) := (CharP.ringChar_zero_iff_CharZero _).1 hchar
    exact globalUnits_surjective_of_proper_reduced_charZero j hnil b y q hq w
  · left
    have hp : (ringChar (IsLocalRing.ResidueField R)).Prime :=
      (CharP.char_is_prime_or_zero (IsLocalRing.ResidueField R) _).resolve_right hchar
    have hcop : h.Coprime (ringChar (IsLocalRing.ResidueField R)) :=
      (hp.coprime_iff_not_dvd.mpr (fun hd =>
        hh ((CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) _ h).mpr hd))).symm
    have hp0 : ((ringChar (IsLocalRing.ResidueField R) : ℕ) :
        IsLocalRing.ResidueField R) = 0 := CharP.cast_eq_zero (IsLocalRing.ResidueField R) _
    refine ⟨ringChar (IsLocalRing.ResidueField R), hcop, ?_⟩
    simpa only [map_natCast, map_zero] using congrArg (structureRingHom y).hom hp0

/-- The nilpotent-thickening step for a closed immersion of the reduced closed fibre into a
higher closed fibre. -/
private lemma pic_eq_one_of_reduced_thickening {R B : Type u} [CommRing R] [IsLocalRing R]
    [CommRing B] {h : ℕ} (hh : (h : IsLocalRing.ResidueField R) ≠ 0)
    {Y W : Scheme.{u}} [CompactSpace W] [CompactSpace Y] [W.IsSeparated] [IsReduced Y]
    (j : Y ⟶ W) [IsClosedImmersion j] (hnil : IsNilpotent j.ker) (b : W ⟶ Spec (.of B))
    (y : Y ⟶ Spec (.of (IsLocalRing.ResidueField R))) [IsProper y]
    (q : B →+* IsLocalRing.ResidueField R) (hq : Function.Surjective q)
    (w : j ≫ b = y ≫ Spec.map (CommRingCat.ofHom q))
    (huW : IsUnit (h : Γ(W, ⊤))) (L : W.Pic) (hL : L ^ h = 1)
    (hY : Scheme.Pic.map j L = 1) : L = 1 := by
  have hh₀ : h ≠ 0 := by
    rintro rfl
    exact hh Nat.cast_zero
  exact pic_eq_one_of_nilpotent_pullback j hnil hh₀ huW
    (unit_kernel_case hh j hnil b y q hq w) L hL hY

private lemma proper_thickening_pic_eq_one {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] {h : ℕ}
    (hh : (h : IsLocalRing.ResidueField R) ≠ 0) (L : X.Pic) (hL : L ^ h = 1)
    (hy : Scheme.Pic.map ((quotientBaseChange f (IsLocalRing.maximalIdeal R)).nilradical.subschemeι ≫
      quotientBaseChangeι f (IsLocalRing.maximalIdeal R)) L = 1)
    (n : ℕ) (hn : 0 < n) :
    Scheme.Pic.map (quotientBaseChangeι f (IsLocalRing.maximalIdeal R ^ n)) L = 1 := by
  have hred := reduction_isReduced_isClosedImmersion_isSurjective_isUniversalHomeomorphism
    (quotientBaseChange f (IsLocalRing.maximalIdeal R))
  have : IsReduced (quotientBaseChange f (IsLocalRing.maximalIdeal R)).nilradical.subscheme :=
    hred.1
  have : Surjective (quotientBaseChange f (IsLocalRing.maximalIdeal R)).nilradical.subschemeι :=
    hred.2.2.1
  have : IsNoetherian (quotientBaseChange f (IsLocalRing.maximalIdeal R ^ n)) :=
    isNoetherian_of_isProper (quotientBaseChangeHom f (IsLocalRing.maximalIdeal R ^ n))
  have : (quotientBaseChange f (IsLocalRing.maximalIdeal R ^ n)).IsSeparated :=
    isSeparated_of_isProper (quotientBaseChangeHom f (IsLocalRing.maximalIdeal R ^ n))
  have : CompactSpace (quotientBaseChange f (IsLocalRing.maximalIdeal R)).nilradical.subscheme :=
    QuasiCompact.compactSpace_of_compactSpace
      ((quotientBaseChange f (IsLocalRing.maximalIdeal R)).nilradical.subschemeι ≫
        quotientBaseChangeHom f (IsLocalRing.maximalIdeal R))
  have : IsClosedImmersion (quotientBaseChangeTransition f
      (Ideal.pow_le_self (I := IsLocalRing.maximalIdeal R) hn.ne')) :=
    isClosedImmersion_quotientBaseChangeTransition f _
  have : Surjective (quotientBaseChangeTransition f
      (Ideal.pow_le_self (I := IsLocalRing.maximalIdeal R) hn.ne')) :=
    surjective_quotientBaseChangeTransition f (IsLocalRing.maximalIdeal R) hn
  have hnil := isNilpotent_ker_of_surjective
    ((quotientBaseChange f (IsLocalRing.maximalIdeal R)).nilradical.subschemeι ≫
      quotientBaseChangeTransition f (Ideal.pow_le_self (I := IsLocalRing.maximalIdeal R) hn.ne'))
  have hu : IsUnit (h : R) := (IsLocalRing.residue_ne_zero_iff_isUnit (h : R)).1 (by
    simpa only [map_natCast] using hh)
  have huW : IsUnit (h : Γ(quotientBaseChange f (IsLocalRing.maximalIdeal R ^ n), ⊤)) := by
    simpa only [map_natCast] using
      hu.map (structureRingHom (quotientBaseChangeι f (IsLocalRing.maximalIdeal R ^ n) ≫ f)).hom
  have hpow : Scheme.Pic.map (quotientBaseChangeι f (IsLocalRing.maximalIdeal R ^ n)) L ^ h = 1 := by
    change (Scheme.Pic.mapHom (quotientBaseChangeι f (IsLocalRing.maximalIdeal R ^ n)) L) ^ h = 1
    rw [← map_pow, hL, map_one]
  refine pic_eq_one_of_reduced_thickening hh
    ((quotientBaseChange f (IsLocalRing.maximalIdeal R)).nilradical.subschemeι ≫
      quotientBaseChangeTransition f (Ideal.pow_le_self (I := IsLocalRing.maximalIdeal R) hn.ne'))
    hnil (quotientBaseChangeHom f (IsLocalRing.maximalIdeal R ^ n))
    ((quotientBaseChange f (IsLocalRing.maximalIdeal R)).nilradical.subschemeι ≫
      quotientBaseChangeHom f (IsLocalRing.maximalIdeal R))
    (Ideal.Quotient.factor (Ideal.pow_le_self hn.ne'))
    (Ideal.Quotient.factor_surjective _) ?_ huW _ hpow ?_
  · rw [Category.assoc, Category.assoc, quotientBaseChangeTransition_hom]
  · rw [← Scheme.Pic.map_comp, Category.assoc, quotientBaseChangeTransition_ι]
    exact hy

/-- Prime-to-residue-characteristic Picard torsion in the kernel of restriction to the
reduced closed fibre of a proper scheme over a noetherian local ring is trivial. -/
lemma pic_eq_one_of_reducedClosedFibre {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] {h : ℕ}
    (hh : (h : IsLocalRing.ResidueField R) ≠ 0) (L : X.Pic) (hL : L ^ h = 1)
    (hy : Scheme.Pic.map ((quotientBaseChange f (IsLocalRing.maximalIdeal R)).nilradical.subschemeι ≫
      quotientBaseChangeι f (IsLocalRing.maximalIdeal R)) L = 1) : L = 1 := by
  let M := (fromSkeleton X.Modules).obj L.val
  let N : LineBundle X := ⟨M, (isLocallyFreeRankOne_iff_isInvertible M).2 L.isInvertible⟩
  have hthick (n : ℕ) (hn : 0 < n) : Nonempty
      ((Scheme.Modules.pullback (quotientBaseChangeι f ((IsLocalRing.maximalIdeal R) ^ n))).obj N.obj ≅
        structureModule (quotientBaseChange f ((IsLocalRing.maximalIdeal R) ^ n))) := by
    apply Scheme.Pic.nonempty_iso_unit_of_map_eq
    rw [← Scheme.Pic.one_eq_mk_unit]
    exact proper_thickening_pic_eq_one f hh L hL hy n hn
  have htriv := nonempty_iso_unit_of_trivial_on_thickenings f N hthick
  rw [Scheme.Pic.one_def]
  exact (Scheme.Pic.eq_ofIsInvertible_iff L _).2 htriv

end Langlands.AbelianScheme.RegularModel
