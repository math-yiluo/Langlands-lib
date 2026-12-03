import Langlands.Correspondence.Laumon.FourierTraitRestriction
import Langlands.Correspondence.Laumon.StrictTargetTraitRange
import Langlands.Correspondence.Laumon.EndProjectiveStalk
import WeilConjectures.AlgebraicGeometry.Sites.StrictLocalizationUniversal
import WeilConjectures.AlgebraicGeometry.Sites.StrictLocalizationOpenImmersion
import WeilConjectures.AlgebraicGeometry.Sites.ArtinVanishing.StrictHenselization

/-!
# The strict target traits as strict localizations

Let `κ` be a finite field, `k ⊆ κ` a subfield, `a ∈ κ`, and `j : Spec k[x] → Y` an open
immersion. The branch map `k[x] → R`, `x ↦ a + t`, into the end ring `R = endRing κ` gives a
henselian trait `b : Spec R → Y`. The strict target trait `Spec R^nr` (`endStrictTrait κ`), with
its geometric closed point in the field of constants, is the strict localization of `Y` at the
image of that geometric point (`isPointedFourierStrictTarget_of_isOpenImmersion`). In
particular both target traits of Laumon's Fourier transform are pointed strict targets:
`finiteFourierTargetTrait k κ a` at a finite point and `infiniteFourierTargetTrait k` at `∞'`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial IsLocalRing

namespace Langlands.Henniart.Laumon

section General

open AlgebraicGeometry.Scheme

variable {P : CommRingCat.{u}} [IsDomain P] [IsRegularRing P] {Y : Scheme.{u}} (j : Spec P ⟶ Y)
  [IsOpenImmersion j] {B : Type u} [CommRing B] [IsStrictlyHenselianLocalRing B]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- **Strict localizations of a regular domain along an open immersion.** Let `j : Spec P → Y`
be an open immersion with `P` a regular domain, `B` a strictly henselian local ring with an
injection `β : P → B` and a local map `ρ : B → Ω` to a separably closed field, and let `x` be the
geometric point `Spec Ω → Spec B → Spec P → Y`. Suppose that every local injection into `B`
from a strictly henselian local ring through which `β` factors is surjective. Then `Spec B`,
with its geometric point `Spec ρ`, is the strict localization of `Y` at `x`.

The universal property of the strict localization of `Spec P` at `x` gives a map
`φ : 𝒪^{sh} → B` compatible with `β` and the geometric points. It is local because units of
`𝒪^{sh}` are detected at the geometric point, injective because `𝒪^{sh}` is a domain algebraic
over `P` and `β` is injective, hence surjective by hypothesis. The strict localization along the
open immersion `j` is an isomorphism. -/
theorem exists_iso_strictLocalization_of_isOpenImmersion (β : P ⟶ .of B)
    (hβ : Function.Injective β) (ρ : CommRingCat.of B ⟶ .of Ω) [IsLocalHom ρ.hom]
    (hsurj : ∀ (A : Type u) [CommRing A] [IsStrictlyHenselianLocalRing A] (φ : A →+* B),
      Function.Injective φ → IsLocalHom φ → ∀ τ : P →+* A, φ.comp τ = β.hom →
        Function.Surjective φ)
    (x : Spec (.of Ω) ⟶ Y) (hx : x = (Spec.map ρ ≫ Spec.map β) ≫ j) :
    ∃ e : Spec (.of B) ≅ strictLocalization x,
      e.hom ≫ strictLocalizationToBase x = Spec.map β ≫ j ∧
        Spec.map ρ ≫ e.hom = Spec.map (strictHenselizationEval x) := by
  subst hx
  have hp₀ : (Spec.map ρ) (IsLocalRing.closedPoint Ω) = IsLocalRing.closedPoint B :=
    IsLocalRing.comap_closedPoint ρ.hom
  obtain ⟨kk, hk, hpk⟩ := exists_hom_strictLocalization_of_isStrictlyHenselianLocalRing
    (Spec.map ρ ≫ Spec.map β) (Spec.map β) (Spec.map ρ) hp₀ rfl
  have hm := isIso_strictLocalizationMap_of_isOpenImmersion j (Spec.map ρ ≫ Spec.map β)
  let φ := Spec.preimage kk
  have hφ : Spec.map φ = kk := Spec.map_preimage kk
  have hτ : toStrictHenselization (Spec.map ρ ≫ Spec.map β) ≫ φ = β := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ, toStrictHenselization, Spec.map_preimage, hk]
  have hev : φ ≫ ρ = strictHenselizationEval (Spec.map ρ ≫ Spec.map β) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ, hpk]
  have hloc : IsLocalHom φ.hom := ⟨fun z hz =>
    (isUnit_iff_strictHenselizationEval_ne_zero z).2 (by
      rw [← hev, CommRingCat.comp_apply]
      exact (hz.map ρ.hom).ne_zero)⟩
  have := isDomain_strictHenselization (Spec.map ρ ≫ Spec.map β)
  have hinj : Function.Injective φ.hom := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hz0
    let := (toStrictHenselization (Spec.map ρ ≫ Spec.map β)).hom.toAlgebra
    have halg := isAlgebraic_strictHenselization (Spec.map ρ ≫ Spec.map β)
    obtain ⟨p, hp0, hp⟩ := halg.isAlgebraic z
    refine Ideal.comap_ne_bot_of_root_mem
      (f := (toStrictHenselization (Spec.map ρ ≫ Spec.map β)).hom) (I := RingHom.ker φ.hom)
      hz0 hz hp0 (by rwa [aeval_def] at hp) ?_
    rw [RingHom.comap_ker, ← CommRingCat.hom_comp, hτ]
    exact (RingHom.injective_iff_ker_eq_bot _).1 hβ
  have hsurj' : Function.Surjective φ.hom :=
    hsurj _ φ.hom hinj hloc (toStrictHenselization (Spec.map ρ ≫ Spec.map β)).hom
      (congrArg CommRingCat.Hom.hom hτ)
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).2 ⟨hinj, hsurj'⟩
  have : IsIso kk := hφ ▸ inferInstance
  refine ⟨asIso kk ≪≫ asIso (strictLocalizationMap j (Spec.map ρ ≫ Spec.map β)), ?_, ?_⟩
  · rw [Iso.trans_hom, asIso_hom, asIso_hom, Category.assoc,
      strictLocalizationMap_comp_strictLocalizationToBase, reassoc_of% hk]
  · rw [Iso.trans_hom, asIso_hom, asIso_hom, reassoc_of% hpk,
      spec_map_strictHenselizationEval_comp_strictLocalizationMap]

end General

section Fourier

-- Elaboration over the strict end ring, a subring of an intermediate field of a separable
-- closure, needs more heartbeats than the defaults.
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

variable {κ : Type u} [Field κ]

/-- Reduction `R^nr → R^nr/(t)` followed by the identification of the residue ring with the
field of constants is a local homomorphism. -/
theorem isLocalHom_strictConstantsResidueEquiv_symm_comp :
    IsLocalHom ((strictConstantsResidueEquiv κ).symm.toRingHom.comp (strictResidue κ)) := by
  refine ⟨fun z hz => ?_⟩
  by_contra hnu
  have hm : z ∈ maximalIdeal (endStrictRing κ) := hnu
  rw [maximalIdeal_endStrictRing] at hm
  have h0 : strictResidue κ z = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hm
  rw [RingHom.comp_apply, h0, map_zero] at hz
  exact not_isUnit_zero hz

/-- The geometric closed point of the strict target trait is the spectrum of reduction to the
field of constants. -/
theorem fourierStrictClosedPoint_eq :
    fourierStrictClosedPoint κ = Spec.map (CommRingCat.ofHom
      ((strictConstantsResidueEquiv κ).symm.toRingHom.comp (strictResidue κ))) := by
  rw [fourierStrictClosedPoint, strictTraitSpecialPoint, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]

variable [Finite κ] {k : Type u} [Field k] [Algebra k κ]

/-- **The strict target trait as a strict localization.** Let `j : Spec k[x] → Y` be an open
immersion, `a ∈ κ`, and `b : Spec R → Y` the henselian trait given by the branch map
`k[x] → R`, `x ↦ a + t`, followed by `j`. Then the strict target trait `Spec R^nr`, with its
geometric closed point in the field of constants, is the strict localization of `Y` at the
image of that geometric point. -/
theorem isPointedFourierStrictTarget_of_isOpenImmersion {Y : Scheme.{u}}
    (j : Spec (.of k[X]) ⟶ Y) [hj : IsOpenImmersion j] (a : κ) (e : FourierEnd) :
    IsPointedFourierStrictTarget (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
      ((endConstantHom κ).comp (algebraMap k κ)) (endConstantHom κ a + endUniformizer κ e))) ≫
        j) := by
  have := isAlgClosed_endConstants κ
  have := isLocalHom_strictConstantsResidueEquiv_symm_comp (κ := κ)
  obtain ⟨E, h1, h2⟩ := exists_iso_strictLocalization_of_isOpenImmersion j
    (CommRingCat.ofHom ((endStrictRingHom κ).comp (Polynomial.eval₂RingHom
      ((endConstantHom κ).comp (algebraMap k κ)) (endConstantHom κ a + endUniformizer κ e))))
    (endStrictRingHom_injective.comp (eval₂RingHom_branch_injective a e))
    (CommRingCat.ofHom ((strictConstantsResidueEquiv κ).symm.toRingHom.comp (strictResidue κ)))
    (fun _ _ _ φ hφ _ τ hτ => surjective_of_comp_eq_branch φ hφ τ a e hτ)
    (fourierStrictClosedPoint κ ≫ fourierStrictTargetMap (Spec.map (CommRingCat.ofHom
      (Polynomial.eval₂RingHom ((endConstantHom κ).comp (algebraMap k κ))
        (endConstantHom κ a + endUniformizer κ e))) ≫ j))
    (by simp only [fourierStrictClosedPoint, strictTraitSpecialPoint, fourierStrictTargetMap,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc])
  refine ⟨E, ?_, ?_⟩
  · rw [h1, fourierStrictTargetMap, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  · exact (congrArg (· ≫ E.hom) fourierStrictClosedPoint_eq).trans h2

/-- The strict target trait at a finite point `a ∈ κ` of the affine target line is a pointed
strict target. -/
theorem isPointedFourierStrictTarget_finiteFourierTargetTrait (a : κ) :
    IsPointedFourierStrictTarget (finiteFourierTargetTrait k κ a) :=
  isPointedFourierStrictTarget_of_isOpenImmersion (affineLine.isoSpecPolynomial k).inv a .dualZero

omit [Finite κ] [Algebra k κ] in
/-- At `∞'` the branch map with `a = 0` is the chart coordinate `1/x' ↦ t`. -/
theorem infiniteFourierTargetTrait_eq :
    infiniteFourierTargetTrait k =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
        ((endConstantHom k).comp (algebraMap k k)) (endConstantHom k 0 +
          endUniformizer k .dualInfinity))) ≫
        ((affineLine.isoSpecPolynomial k).inv ≫ infinityChart (Spec (.of k))) := by
  rw [Algebra.algebraMap_self, RingHom.comp_id, map_zero, zero_add, infiniteFourierTargetTrait,
    endTraitToProjectiveLine, endTraitToChart, Category.assoc]
  rfl

omit [Finite κ] [Algebra k κ] in
/-- The strict target trait at `∞'` is a pointed strict target. -/
theorem isPointedFourierStrictTarget_infiniteFourierTargetTrait [Finite k] :
    IsPointedFourierStrictTarget (infiniteFourierTargetTrait k) := by
  rw [infiniteFourierTargetTrait_eq]
  exact isPointedFourierStrictTarget_of_isOpenImmersion _ 0 .dualInfinity
    (hj := @IsOpenImmersion.comp _ _ _ _ _ inferInstance (isOpenImmersion_infinityChart _))

end Fourier

end Langlands.Henniart.Laumon
