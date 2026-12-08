import Langlands.Shimura.PEL.HarrisKottwitzGenericFibre
import Langlands.Shimura.PEL.HarrisKottwitzPlaceModelNaturality
import Langlands.Shimura.PEL.HarrisKottwitzSpecialFrobenius
import Langlands.Shimura.PEL.HarrisTaylorCMTameIntegralTower
import Langlands.Shimura.Unitary.KottwitzFrameHarrisCMComparison

/-! # The integral Harris Hecke correspondence and its closed fibre -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsDedekindDomain NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.KottwitzDual Langlands.Shimura.KottwitzUnramified

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.KottwitzPointCount

section Trait

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove F (rationalPrimePlace p))

private theorem primeLocal_isUnit (a :
    Algebra.algebraMapSubmonoid (𝓞 F) (Ideal.span {(p : ℤ)}).primeCompl) :
    IsUnit (algebraMap (𝓞 F) (CMIntegralTraitRing v.1) a) := by
  obtain ⟨_, ⟨z, hz, rfl⟩⟩ := a
  have hp : (p : 𝓞 F) ∈ v.1.asIdeal := (liesOver_rationalPrimePlace_iff p v.1).mp v.2
  have hprime := Langlands.primeLocalIntegers_isPrime p
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot, Int.natCast_eq_zero]
    exact (Fact.out : p.Prime).ne_zero
  have hspan : Ideal.span {(p : ℤ)} = v.1.asIdeal.under ℤ :=
    (hprime.isMaximal hne).eq_of_le
      (Ideal.IsPrime.ne_top inferInstance)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
        simpa [Ideal.under, Ideal.mem_comap] using hp)))
  exact IsLocalization.map_units (M := v.1.asIdeal.primeCompl)
    (CMIntegralTraitRing v.1) ⟨_, fun h => hz (hspan.symm ▸ h)⟩

/-- Localize the prime-local PEL base at the actual place `v`. -/
def primeLocalToTrait : PrimeLocalRingOfIntegers F p →+* CMIntegralTraitRing v.1 :=
  IsLocalization.lift (primeLocal_isUnit v)

/-- The trait of `v` over the base of the prime-local PEL presheaf. -/
def traitToPrimeLocal :
    Spec (.of (CMIntegralTraitRing v.1)) ⟶ Spec (.of (PrimeLocalRingOfIntegers F p)) :=
  Spec.map (CommRingCat.ofHom (primeLocalToTrait v))

/-- The trait map and the prime-local generic map have the same generic point. -/
theorem cmIntegralTraitGenericMap_comp_traitToPrimeLocal :
    cmIntegralTraitGenericMap v.1 ≫ traitToPrimeLocal v = primeLocalGenericMap F p := by
  have hcomp : (algebraMap (CMIntegralTraitRing v.1) F).comp (primeLocalToTrait v) =
      primeLocalRingOfIntegersToField F p := by
    apply IsLocalization.ringHom_ext
      (Algebra.algebraMapSubmonoid (𝓞 F) (Ideal.span {(p : ℤ)}).primeCompl)
    ext a
    simp only [RingHom.comp_apply, primeLocalToTrait, primeLocalRingOfIntegersToField,
      IsLocalization.lift_eq]
    exact (IsScalarTower.algebraMap_apply (𝓞 F) (CMIntegralTraitRing v.1) F a).symm
  rw [cmIntegralTraitGenericMap, traitToPrimeLocal, primeLocalGenericMap, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) hcomp

/-- The level scheme after base change to the trait of `v`. -/
abbrev traitModel (S : PrimeLocalBases F p) : Over (Spec (.of (CMIntegralTraitRing v.1))) :=
  (Over.pullback (traitToPrimeLocal v)).obj S.obj

/-- The level map after base change to the trait of `v`. -/
def traitLevelMap {SV SU : PrimeLocalBases F p} (a : SV ⟶ SU) :
    traitModel v SV ⟶ traitModel v SU :=
  (Over.pullback (traitToPrimeLocal v)).map a.hom

/-- The level map on the special fibre over the residue field of `v`. -/
def closedLevelMap {SV SU : Over (Spec (.of (CMIntegralTraitRing v.1)))} (a : SV ⟶ SU) :
    placeClosedFibre v.1 SV.hom ⟶ placeClosedFibre v.1 SU.hom :=
  ((Over.pullback (cmIntegralTraitClosedMap v.1)).map a).left

variable {SV SU : Over (Spec (.of (CMIntegralTraitRing v.1)))} (a : SV ⟶ SU)

@[reassoc]
theorem closedLevelMap_fst :
    closedLevelMap v a ≫ pullback.fst SU.hom (cmIntegralTraitClosedMap v.1) =
      pullback.fst SV.hom (cmIntegralTraitClosedMap v.1) ≫ a.left := by
  simp [closedLevelMap, Over.pullback]
  exact pullback.lift_fst _ _ _

@[reassoc]
theorem closedLevelMap_snd :
    closedLevelMap v a ≫ placeClosedFibreStructure v.1 SU.hom =
      placeClosedFibreStructure v.1 SV.hom :=
  Over.w ((Over.pullback (cmIntegralTraitClosedMap v.1)).map a)

/-- The level map on the geometric special fibre. -/
abbrev geometricLevelMap :
    placeGeometricSpecialFibre v.1 SV.hom ⟶ placeGeometricSpecialFibre v.1 SU.hom :=
  placeGeometricSpecialFibreMap v.1 SU.hom SV.hom a.left (Over.w a)

/-- The geometric level map is over the level map on the closed fibre. -/
theorem geometricLevelMap_closed :
    geometricLevelMap v a ≫ placeGeometricSpecialToClosedFibre v.1 SU.hom =
      placeGeometricSpecialToClosedFibre v.1 SV.hom ≫ closedLevelMap v a := by
  apply pullback.hom_ext
  · let projection (S : Over (Spec (.of (CMIntegralTraitRing v.1)))) :
        placeClosedFibre v.1 S.hom ⟶ S.left :=
      pullback.fst S.hom (cmIntegralTraitClosedMap v.1)
    change (geometricLevelMap v a ≫ placeGeometricSpecialToClosedFibre v.1 SU.hom) ≫
        projection SU =
      (placeGeometricSpecialToClosedFibre v.1 SV.hom ≫ closedLevelMap v a) ≫ projection SU
    have hProjection (S : Over (Spec (.of (CMIntegralTraitRing v.1)))) :
        placeGeometricSpecialToClosedFibre v.1 S.hom ≫ projection S =
          placeGeometricSpecialProjection v.1 S.hom :=
      placeGeometricSpecialToClosedFibre_fst v.1 S.hom
    have hClosed : closedLevelMap v a ≫ projection SU = projection SV ≫ a.left :=
      closedLevelMap_fst v a
    simp only [Category.assoc, hProjection, geometricLevelMap, placeGeometricSpecialFibreMap_over,
      hClosed]
    rw [← Category.assoc (placeGeometricSpecialToClosedFibre v.1 SV.hom) (projection SV) a.left,
      hProjection]
    rfl
  · simp only [Category.assoc, placeGeometricSpecialToClosedFibre_snd,
      geometricLevelMap, placeGeometricSpecialFibreMap_snd_assoc, closedLevelMap_snd]

end Trait

section Places

variable {E K : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {p : ℕ} [Fact p.Prime] (θ : ℂ →+* PadicAlgCl p)

omit [NumberField E] in
/-- The trait selected using the conjugated embedding pulls back to the place
selected by `θ` under the conjugation of the rational CM base. -/
theorem harrisPlace_conjugatedBase (i : K →+* ℂ) :
    placeConj (E := E) (rationalPrimePlace p)
      (harrisPlace p (θ.comp (starRingEnd ℂ)) i) = harrisPlace p θ i := by
  have h : harrisPlace p (θ.comp (starRingEnd ℂ)) i =
      harrisPlace p θ (ComplexEmbedding.conjugate i) := by
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    ext x
    simp only [harrisPlace_val, harrisPrime_asIdeal, mem_embeddingIdeal]
    rfl
  rw [h, harrisPlace_conjugate E, placeConj_placeConj]

variable {A : Type} [Ring A] [Algebra E A] [Algebra K A]
  {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
  {ι : L →+* K} {τ₀ : L →+* ℂ} {σ : SecondKindInvolution E K A} {n : ℕ}
  (C : HarrisSignatureCharts σ n (harrisCMSection E ι τ₀))

/-- The degree of the unramified extension for the `j`th CM residue-field Frobenius
is obtained by dividing that total degree by the reflex degree for the test exponent. -/
theorem harrisReflexExtensionDegree
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) (j : ℕ) :
    let f := localDegree p θ C.hodgeFunction
    let r := inertiaDegree (harrisPlace p θ C.distinguishedEmbedding) * j
    f * (r / f) = r := by
  have hdiv : localDegree p θ C.hodgeFunction ∣
      inertiaDegree (harrisPlace p θ C.distinguishedEmbedding) := by
    by_cases hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished
    · rw [localDegree_eq_inertiaDegree_harrisCM C θ hrank hunr]
      exact dvd_refl _
    · obtain ⟨hn, hplaces⟩ := not_or.mp hrank
      have h₂ : n = 2 := by
        have := C.rank_gt_one
        omega
      have heq (τ : E →+* ℝ) : τ = C.distinguished := by
        by_contra hne
        exact hplaces ⟨τ, hne⟩
      let : Subsingleton (E →+* ℝ) := ⟨fun τ υ => (heq τ).trans (heq υ).symm⟩
      have hf : localDegree p θ C.hodgeFunction = 1 := by
        change hodgeOrbitDegree (frobeniusPerm K p θ) C.hodgeFunction = 1
        apply le_antisymm
        · exact Nat.find_min' (exists_pow_preserves _ _) ⟨Nat.one_pos,
            fun i => by rw [C.hodgeFunction_eq_one h₂, C.hodgeFunction_eq_one h₂]⟩
        · exact hodgeOrbitDegree_pos _ _
      rw [hf]
      exact one_dvd _
  exact Nat.mul_div_cancel' (hdiv.mul_right j)

end Places

end Langlands.Shimura.PEL.KottwitzPointCount
