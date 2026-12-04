import Langlands.Global.AdelicTwistedPairingConeTerm
import Langlands.Global.AdelicNestedExponentPairingProof
import Langlands.Global.AdelicTruncatedInnerProductPolyExpStatement

/-! # Exponents and measures of the `Q`-term of Lapid's twisted integral

* `twistedPairingConeExponent_comp_weightCoordinates_add`: the exponent of the cone integral of the `Q`-term at
  the vertex `t(T)`, added to an exponent of the Levi inner product (Lapid 2011, formula (11)),
  is an exponent of Lapid's Lemma 5 (2).
* `integral_parabolicNormOneQuotientMeasure_eq`: the integral over `Q(F) \ G(𝔸)¹` for the quotient
  of a Haar measure `μ₁` is a multiple of the integral for the quotient of the canonical Haar
  measure. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Classical

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions ArthurParabolicSpaces PositiveRealTorus

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "Δf" => simpleFinset ν hG hi

section Exponents

variable {SQ : Finset (characterLattice T)} (hSQ : SQ ⊆ simpleFinset ν hG hi)

include hSQ in
/-- **The exponent identity.** Let `S ⊆ Q` be standard parabolic subgroups and `λ`, `λ'`
parameters of `S` with restrictions `κ`, `κ'` to the split component of `Q`. Then, as linear forms
of `T ∈ 𝔞_0`,
`twistedPairingConeExponent ω (κ + conj κ' − 2ρ_Q)(t(T)) + ⟨λ + conj λ' − 2ρ_S, (T − T_Q)_S⟩ =
ω(T_Q − T_G) + ⟨λ + conj λ' − 2ρ_S, (T − T_G)_S⟩`. -/
theorem twistedPairingConeExponent_comp_weightCoordinates_add (ω₀ : V T →ₗ[ℝ] ℂ)
    {S : Langlands.Global.StandardIndex F G i ν} (hS : S ≤ Q[SQ])
    (lamS lamS' : ComplexCharacterParameter F ((𝓕).P S))
    {κ κ' : ComplexCharacterParameter F ((𝓕).P Q[SQ])}
    (hκ : (𝓕).nestedExponentRestrict hS lamS = κ)
    (hκ' : (𝓕).nestedExponentRestrict hS lamS' = κ') :
    (twistedPairingConeExponent hG hi hν D SQ ω₀ (κ + parameterConj F ((𝓕).P Q[SQ]) κ' -
          (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]))).comp
        (ArthurRelative.weightCoordinates hG hi ν D SQ Δf) +
      relativeTruncatedInnerProductExponent F i ν hG hi hν D (SQ : Set Roots) S lamS lamS' =
    ω₀.comp (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) -
        ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν)) +
      truncatedInnerProductExponent F i ν hG hi hν D S lamS lamS' := by
  subst hκ hκ'
  let := (𝓕).affineP S
  let := (𝓕).finiteTypeP S
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  apply LinearMap.ext
  intro Tp
  obtain ⟨Y, hY⟩ : ∃ Y : V T, Y = ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) Tp -
      ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) Tp := ⟨_, rfl⟩
  have hv : ArthurRelative.splitCoordinateVector hG hi ν D SQ Δf (coe_simpleFinset_subset hG hi)
      (ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp) = Y := by
    rw [hY, ArthurRelative.splitCoordinateVector_weightCoordinates hG hi D hν hSQ
      (coe_simpleFinset_subset hG hi) Tp, coe_simpleFinset hG hi]
  have hlog : splitLog hG hi hν SQ (coneIndexLinearEquiv hG hi hν SQ
      (ArthurRelative.weightCoordinates hG hi ν D SQ Δf Tp)) =
      toCharacterDual F i ν (Q[SQ]).1 Y :=
    congrArg (toCharacterDual F i ν (Q[SQ]).1)
      ((relativeSplitVector_coneIndex hG hi hν D SQ hSQ _).trans hv)
  have hYann : Y ∈ rootAnnihilator T (Q[SQ]).1 := by
    rw [hY]
    refine (mem_rootAnnihilator _ _).mpr fun β hβ => ?_
    have hβQ : β ∈ (SQ : Set Roots) := (show β ∈ (SQ : Set Roots) ∩ Δ from hβ).1
    rw [map_sub, (mem_rootAnnihilator _ _).mp
        (ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν hSQΔ Tp) β hβQ,
      (mem_rootAnnihilator _ _).mp
        (ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν subset_rfl Tp) β
        (hSQΔ hβQ), sub_zero]
  have hπY : ArthurRelative.levelProjection hG hi ν D (Q[SQ]).1 Y = Y :=
    ArthurRelative.levelProjection_eq_self hG hi D hν (Q[SQ]).2 hYann
  have hrestr : (𝓕).nestedExponentRestrict hS (lamS + parameterConj F ((𝓕).P S) lamS' -
      (2 : ℂ) • halfModulusParameter F ((𝓕).P S)) =
      (𝓕).nestedExponentRestrict hS lamS +
        parameterConj F ((𝓕).P Q[SQ]) ((𝓕).nestedExponentRestrict hS lamS') -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ]) := by
    rw [map_sub, map_add, map_smul,
      (nestedExponentPairing F G T i ν hG hi hν D S Q[SQ] hS lamS').2,
      (𝓕).nestedExponentRestrict_halfModulusParameter hS]
  have hkey : complexParameterPairing F ((𝓕).P S) (lamS + parameterConj F ((𝓕).P S) lamS' -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P S)) (toCharacterDual F i ν S.1 Y) =
      complexParameterPairing F ((𝓕).P Q[SQ]) ((𝓕).nestedExponentRestrict hS lamS +
        parameterConj F ((𝓕).P Q[SQ]) ((𝓕).nestedExponentRestrict hS lamS') -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P Q[SQ])) (toCharacterDual F i ν (Q[SQ]).1 Y) := by
    have h := LinearMap.congr_fun (nestedExponentPairing F G T i ν hG hi hν D S Q[SQ] hS
      (lamS + parameterConj F ((𝓕).P S) lamS' -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P S))).1 Y
    have h' : complexParameterPairing F ((𝓕).P S) (lamS + parameterConj F ((𝓕).P S) lamS' -
          (2 : ℂ) • halfModulusParameter F ((𝓕).P S))
          (toCharacterDual F i ν S.1 (ArthurRelative.levelProjection hG hi ν D (Q[SQ]).1 Y)) =
        complexParameterPairing F ((𝓕).P Q[SQ]) ((𝓕).nestedExponentRestrict hS
          (lamS + parameterConj F ((𝓕).P S) lamS' -
            (2 : ℂ) • halfModulusParameter F ((𝓕).P S)))
          (toCharacterDual F i ν (Q[SQ]).1 Y) := h
    rw [hπY, hrestr] at h'
    exact h'
  have hrel : relativeTruncatedInnerProductExponent F i ν hG hi hν D (SQ : Set Roots) S lamS
      lamS' Tp =
      complexParameterPairing F ((𝓕).P S) (lamS + parameterConj F ((𝓕).P S) lamS' -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P S))
        (toCharacterDual F i ν S.1
          (Tp - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) Tp)) := rfl
  have htr : truncatedInnerProductExponent F i ν hG hi hν D S lamS lamS' Tp =
      complexParameterPairing F ((𝓕).P S) (lamS + parameterConj F ((𝓕).P S) lamS' -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P S))
        (toCharacterDual F i ν S.1
          (Tp - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) Tp)) := rfl
  have hsplit : Tp - ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν) Tp =
      (Tp - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) Tp) + Y := by
    rw [hY]
    abel
  have hadd : complexParameterPairing F ((𝓕).P S) (lamS + parameterConj F ((𝓕).P S) lamS' -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P S))
        (toCharacterDual F i ν S.1
          (Tp - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) Tp + Y)) =
      complexParameterPairing F ((𝓕).P S) (lamS + parameterConj F ((𝓕).P S) lamS' -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P S))
        (toCharacterDual F i ν S.1
          (Tp - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) Tp)) +
      complexParameterPairing F ((𝓕).P S) (lamS + parameterConj F ((𝓕).P S) lamS' -
        (2 : ℂ) • halfModulusParameter F ((𝓕).P S)) (toCharacterDual F i ν S.1 Y) :=
    (congrArg _ (map_add (toCharacterDual F i ν S.1) _ _)).trans (map_add _ _ _)
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, ← hY, twistedPairingConeExponent_apply, hv, hlog, hrel, htr, hsplit, hadd, hkey]
  ring

end Exponents

section QuotientMeasure

omit [Mono i.hom.hom.left] in
/-- The quotient measure on `P(F) \ G(𝔸)¹` of a Haar measure `μ₁` of `G(𝔸)¹` is a multiple of the
quotient of the canonical Haar measure. -/
theorem parabolicNormOneQuotientMeasure_eq_smul (J : Set Roots)
    (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure] :
    parabolicNormOneQuotientMeasure i ν J μ₁ =
      Measure.haarScalarFactor μ₁ (Measure.haar : Measure (normOneSubgroup F G)) •
        LeftCosetSpace.haarQuotientMeasure (parabolicNormOneSubgroup i ν J)
          (isDiscrete_parabolicNormOneSubgroup i ν J) := by
  set s := Measure.haarScalarFactor μ₁ (Measure.haar : Measure (normOneSubgroup F G))
  have hμs : μ₁ = s • (Measure.haar : Measure (normOneSubgroup F G)) :=
    Measure.isMulLeftInvariant_eq_smul μ₁ Measure.haar
  unfold parabolicNormOneQuotientMeasure LeftCosetSpace.haarQuotientMeasure
    LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
  rw [hμs, Measure.restrict_smul, Measure.map_smul]
  exact (LeftCosetSpace.measurable_mk _).aemeasurable

include hν in
/-- **Integrals over `Q(F) \ G(𝔸)¹` for two normalizations.** For `S ⊆ Δ_0`, a Haar measure `μ₁`
of `G(𝔸)¹` and a function `g` on `G(𝔸)¹`: integrability of `q ↦ g(q.out)` for the quotient of the
canonical Haar measure by the rational points of the parabolic `P_S` of the canonical family
gives integrability for the quotient measure of `μ₁`
(`parabolicNormOneQuotientMeasure`), and the integral for the latter is the Haar scalar factor
times the integral for the former. -/
theorem integral_parabolicNormOneQuotientMeasure_eq {S : Finset Roots}
    (hS : S ⊆ simpleFinset ν hG hi) (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure]
    (g : normOneSubgroup F G → ℂ) :
    (Integrable (fun q : LeftCosetSpace (parabolicRationalNormOneSubgroup ((𝓕).p Q[S])) => g q.out)
        (LeftCosetSpace.haarQuotientMeasure (parabolicRationalNormOneSubgroup ((𝓕).p Q[S]))
          (isDiscrete_parabolicRationalNormOneSubgroup _)) →
      Integrable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν (S : Set Roots)) => g q.out)
        (parabolicNormOneQuotientMeasure i ν (S : Set Roots) μ₁)) ∧
    (Integrable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν (S : Set Roots)) => g q.out)
        (parabolicNormOneQuotientMeasure i ν (S : Set Roots)
          (Measure.haar : Measure (normOneSubgroup F G))) →
      Integrable (fun q : LeftCosetSpace (parabolicRationalNormOneSubgroup ((𝓕).p Q[S])) => g q.out)
        (LeftCosetSpace.haarQuotientMeasure (parabolicRationalNormOneSubgroup ((𝓕).p Q[S]))
          (isDiscrete_parabolicRationalNormOneSubgroup _))) ∧
    ∫ q : LeftCosetSpace (parabolicNormOneSubgroup i ν (S : Set Roots)), g q.out
        ∂(parabolicNormOneQuotientMeasure i ν (S : Set Roots) μ₁) =
      Measure.haarScalarFactor μ₁ (Measure.haar : Measure (normOneSubgroup F G)) •
        ∫ q : LeftCosetSpace (parabolicRationalNormOneSubgroup ((𝓕).p Q[S])), g q.out
          ∂(LeftCosetSpace.haarQuotientMeasure (parabolicRationalNormOneSubgroup ((𝓕).p Q[S]))
            (isDiscrete_parabolicRationalNormOneSubgroup _)) := by
  have key : ∀ (Γ' : Subgroup (normOneSubgroup F G))
      (hd : IsDiscrete (Γ' : Set (normOneSubgroup F G))),
      parabolicNormOneSubgroup i ν (S : Set Roots) = Γ' →
      (Integrable (fun q : LeftCosetSpace Γ' => g q.out)
          (LeftCosetSpace.haarQuotientMeasure Γ' hd) →
        Integrable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν (S : Set Roots)) =>
          g q.out) (parabolicNormOneQuotientMeasure i ν (S : Set Roots) μ₁)) ∧
      (Integrable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν (S : Set Roots)) =>
          g q.out) (parabolicNormOneQuotientMeasure i ν (S : Set Roots)
            (Measure.haar : Measure (normOneSubgroup F G))) →
        Integrable (fun q : LeftCosetSpace Γ' => g q.out)
          (LeftCosetSpace.haarQuotientMeasure Γ' hd)) ∧
      ∫ q : LeftCosetSpace (parabolicNormOneSubgroup i ν (S : Set Roots)), g q.out
          ∂(parabolicNormOneQuotientMeasure i ν (S : Set Roots) μ₁) =
        Measure.haarScalarFactor μ₁ (Measure.haar : Measure (normOneSubgroup F G)) •
          ∫ q : LeftCosetSpace Γ', g q.out ∂(LeftCosetSpace.haarQuotientMeasure Γ' hd) := by
    rintro Γ' hd rfl
    have hdisc := parabolicNormOneQuotientMeasure_eq_smul (i := i) (ν := ν) (S : Set Roots) μ₁
    refine ⟨fun h => ?_, fun h => h, ?_⟩
    · rw [hdisc]
      exact Integrable.smul_measure (c := ((Measure.haarScalarFactor μ₁
        (Measure.haar : Measure (normOneSubgroup F G)) : ℝ≥0) : ℝ≥0∞)) h ENNReal.coe_ne_top
    · rw [hdisc]
      exact integral_smul_nnreal_measure _ _
  exact key _ _ (parabolicNormOneSubgroup_eq_familyParabolic hG hi hν hS)

end QuotientMeasure

end Langlands.Global.ArthurTruncation
