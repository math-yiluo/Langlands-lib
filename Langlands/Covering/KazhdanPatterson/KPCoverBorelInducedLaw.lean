import Langlands.Covering.GenuineBorelIntertwiningTorusLaw
import Langlands.Covering.KazhdanPatterson.KPCoverBorelIntertwiningOperator

/-! # The inducing law of the standard Borel intertwining operator -/

noncomputable section

universe u w

open Filter MeasureTheory NumberField Topology
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GroupScheme.GeneralLinear
open Langlands.NormalizedTwoCocycle.Extension (projection)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type w} [Group E] [TopologicalSpace E]
  (p : E →* AdelicGL K r) {σ : RationalGL K r →* E}

/-- The subspace satisfying the left inducing laws on `M` and the standard adelic block
unipotent lifts. -/
def borelInducedLawSubmodule (U : UnipotentLiftFamily p σ) (M : Subgroup E)
    (hM : M ≤ borelPreimage p) (ω : M →* ℂˣ) : Submodule ℂ (E → ℂ) where
  carrier := {f | IsBorelInducedLaw p U M hM ω f}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hfT, hfU⟩ ⟨hgT, hgU⟩
    refine ⟨fun m x => ?_, fun h y x => ?_⟩
    · simp only [Pi.add_apply, hfT m x, hgT m x, mul_add]
    · simp only [Pi.add_apply, hfU h y x, hgU h y x]
  smul_mem' := by
    rintro z f ⟨hfT, hfU⟩
    refine ⟨fun m g => ?_, fun h x g => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hfT m g]
      ring
    · simp only [Pi.smul_apply, hfU h x g]

theorem mem_borelInducedLawSubmodule (U : UnipotentLiftFamily p σ) (M : Subgroup E)
    (hM : M ≤ borelPreimage p) (ω : M →* ℂˣ) (f : E → ℂ) :
    f ∈ borelInducedLawSubmodule p U M hM ω ↔ IsBorelInducedLaw p U M hM ω f :=
  Iff.rfl

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

private local instance {K : Type u} [Field K] [NumberField K] : MeasurableSpace (Adeles K) :=
  borel _

variable {K : Type u} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "hM" => kpPowerCenterPreimage_le_borelPreimage D c
local notation "diag" => diagonalMatrixUnits (Adeles K)

private theorem borelHeightCharacter_mul (ν : Fin r → ℂ) (s t : Fin r → Ideles K) :
    borelHeightCharacter ν (s * t) = borelHeightCharacter ν s * borelHeightCharacter ν t := by
  simp only [borelHeightCharacter, Pi.mul_apply, map_mul, Units.val_mul,
    NNReal.coe_mul, Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    Complex.mul_cpow_ofReal_nonneg (IdeleAbsoluteValue.full_pos K (s i)).le
      (IdeleAbsoluteValue.full_pos K (t i)).le (ν i)

private theorem borelHeightCharacter_ne_zero (ν : Fin r → ℂ) (t : Fin r → Ideles K) :
    borelHeightCharacter ν t ≠ 0 := by
  rw [borelHeightCharacter_eq_exp_sum]
  exact Complex.exp_ne_zero _

/-- The Iwasawa height twist transports the inducing law to the twisted
power-center character. -/
theorem flatBorelFamily_inducedLaw_iff [TopologicalSpace E]
    (U : UnipotentLiftFamily p σ) (ω : M →* ℂˣ)
    (ν : Fin r → ℂ) (f : E → ℂ) :
    IsBorelInducedLaw p U M hM (kpEisensteinTwist D c ν ω) (flatBorelFamily p f ν) ↔
      IsBorelInducedLaw p U M hM ω f := by
  have htorus (m : M) (g : E) :
      flatBorelFamily p f ν (m * g) =
        (kpEisensteinTwist D c ν ω m : ℂ) * (borelHalfModulus p ⟨m, hM m.property⟩ : ℂ) *
          flatBorelFamily p f ν g ↔
      f (m * g) = (ω m : ℂ) * (borelHalfModulus p ⟨m, hM m.property⟩ : ℂ) * f g := by
    let s := kpPowerCenterCoordinates D c m
    have hs : p m = diag s := (kpPowerCenterCoordinates_spec D c m).symm
    have hp : p m ∈ upperTriangularSubgroup r (Adeles K) := by
      rw [hs]
      change (diag s).val.IsUpperTriangular
      rw [diagonalMatrixUnits_val]
      exact Matrix.blockTriangular_diagonal _
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
    have hmt : IsBorelIwasawaDiagonal (p ((m : E) * g)) (s * t) := by
      rw [map_mul]
      refine ht.mul_left hp fun i => ?_
      rw [hs, diagonalMatrixUnits_val, Matrix.diagonal_apply_eq]
    rw [isFlatBorelFamily_flatBorelFamily p f _ _ _ hmt,
      isFlatBorelFamily_flatBorelFamily p f _ _ _ ht,
      kpEisensteinTwist_apply, ← show s = kpPowerCenterCoordinates D c m from rfl,
      borelHeightCharacter_mul]
    let δ := (borelHalfModulus p ⟨m, hM m.property⟩ : ℂ)
    let a := borelHeightCharacter ν s
    let b := borelHeightCharacter ν t
    change (a * b) * f (m * g) = ((ω m : ℂ) * a) * δ * (b * f g) ↔ _
    rw [show ((ω m : ℂ) * a) * δ * (b * f g) = (a * b) * ((ω m : ℂ) * δ * f g) by ring]
    exact mul_right_inj' (mul_ne_zero (borelHeightCharacter_ne_zero ν s)
      (borelHeightCharacter_ne_zero ν t))
  have hunip {a b : ℕ} (h : a + b = r) (x : AdelicBlockUnipotent K a b) (g : E) :
      flatBorelFamily p f ν (U.lift h x * g) = flatBorelFamily p f ν g ↔
        f (U.lift h x * g) = f g := by
    have hx : p (U.lift h x) ∈ upperUnipotent r (Adeles K) := by
      have hpx : p (U.lift h x) = blockUnipotent h (Multiplicative.toAdd x) :=
        U.isUnipotentLift h (Multiplicative.toAdd x)
      rw [hpx]
      exact blockUnipotent_mem_upperUnipotent h _
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
    have ht' : IsBorelIwasawaDiagonal (p (U.lift h x * g)) t := by
      rw [map_mul]
      simpa only [one_mul] using ht.mul_left (s := 1) hx.1 (fun i => by simpa using hx.2 i)
    rw [isFlatBorelFamily_flatBorelFamily p f _ _ _ ht',
      isFlatBorelFamily_flatBorelFamily p f _ _ _ ht]
    exact mul_right_inj' (borelHeightCharacter_ne_zero ν t)
  exact ⟨fun h => ⟨fun m g => (htorus m g).mp (h.1 m g),
      fun h' x g => (hunip h' x g).mp (h.2 h' x g)⟩,
    fun h => ⟨fun m g => (htorus m g).mpr (h.1 m g),
      fun h' x g => (hunip h' x g).mpr (h.2 h' x g)⟩⟩

variable (s : Equiv.Perm (Fin r))

set_option maxHeartbeats 800000 in
private theorem isConjugateCharacter_twist
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) (ν : Fin r → ℂ)
    {ω ω' : kpPowerCenterPreimage D c →* ℂˣ}
    (hω : IsConjugateCharacter («M» := M) (σ (permGL K s)) ω ω') :
    IsConjugateCharacter («M» := M) (σ (permGL K s)) (kpEisensteinTwist D c ν ω)
      (kpEisensteinTwist D c (kpWeylParameter s ν) ω') := by
  let x := σ (permGL K s)
  obtain ⟨hx, hω'⟩ := hω
  let C := ((M).normalizerMonoidHom (⟨x, hx⟩ : Subgroup.normalizer (M : Set E))⁻¹).toMonoidHom
  refine ⟨hx, ?_⟩
  apply MonoidHom.ext
  intro m
  apply Units.ext
  change (kpEisensteinTwist D c (kpWeylParameter s ν) ω' m : ℂ) =
    (kpEisensteinTwist D c ν ω (C m) : ℂ)
  have hm : (C m : E) = x⁻¹ * m * x := by
    change x⁻¹ * m * (x⁻¹)⁻¹ = _
    rw [inv_inv]
  have hpx : p x = permGL (Adeles K) s := by
    rw [show x = σ (permGL K s) from rfl, hσ]
    exact map_permGL _ s
  have hd : kpPowerCenterCoordinates D c (C m) = kpPowerCenterCoordinates D c m ∘ s := by
    have hp : diag (kpPowerCenterCoordinates D c (C m)) =
        diag (kpPowerCenterCoordinates D c m ∘ s) := by
      rw [kpPowerCenterCoordinates_spec, hm, map_mul, map_mul, map_inv, hpx,
        ← kpPowerCenterCoordinates_spec D c m, permGL_inv_mul_diagonalMatrixUnits_mul]
    funext i
    apply Units.ext
    simpa only [diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] using
      congrArg (fun y : AdelicGL K r => y.val i i) hp
  have hp : borelHeightCharacter ν (kpPowerCenterCoordinates D c m ∘ s) =
      borelHeightCharacter (kpWeylParameter s ν) (kpPowerCenterCoordinates D c m) := by
    unfold borelHeightCharacter
    exact Fintype.prod_equiv s _ _ fun i => by simp [kpWeylParameter]
  rw [kpEisensteinTwist_apply, kpEisensteinTwist_apply, hd, hp, hω']
  rfl

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hpowers : ∀ a : A, a ^ n = 1)

set_option maxHeartbeats 1200000 in
/-- The normalized Borel operator of a KP section satisfies the inducing law for the
Weyl-conjugate character. -/
theorem kpStandardBorelIntertwiningOperator_mem_inducedLawSubmodule
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    {ω ω' : kpPowerCenterPreimage D c →* ℂˣ} {f : E → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (hω : IsConjugateCharacter («M» := M) (σ (permGL K s)) ω ω')
    (haar : Measure (Adeles K)) (hhaar : IsCovolumeOneAdeleHaar haar) (ν : Fin r → ℂ) :
    letI := D.adelicTopology
    kpStandardBorelIntertwiningOperator D σ hpowers s f ν ∈
      borelInducedLawSubmodule p (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ)
        M hM ω' := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have : haar.IsAddHaarMeasure := hhaar.1
  let := adeles_locallyCompactSpace K
  let := adeles_secondCountableTopology K
  let : SigmaCompactSpace (Adeles K) := sigmaCompactSpace_of_locallyCompact_secondCountable
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ
  let hn := Nat.pos_of_neZero n
  let hcent := kpNumberFieldAdelicProjection_ker_le_center D
  let hpow := kpNumberFieldAdelicProjection_ker_pow_eq_one D hpowers
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  let L := (borelUnipotentSplitting hcent hpow hn hsurj).val
  have hL : IsCompatibleBorelLift U L :=
    isCompatibleBorelLift_splitting U hn hcent hpow hsurj
  have hT : M ≤ borelTorusPreimage p :=
    fun m hm => mem_borelTorusPreimage_iff.mpr ⟨_, (kpPowerCenterCoordinates_spec D c ⟨m, hm⟩).symm⟩
  have hF := (flatBorelFamily_inducedLaw_iff D c σ U ω ν f).mpr hf.1.2.2.2
  have hI := isBorelInducedLaw_borelIntertwiningIntegral U hn hcent hpow L hL haar M hM hT s
    (kpEisensteinTwist D c ν ω) (kpEisensteinTwist D c (kpWeylParameter s ν) ω')
    (isConjugateCharacter_twist D c σ s hσ ν hω) _ hF
  let ψ := kpStandardBorelIntertwiningOperator D σ hpowers s f ν
  have heq : borelIntertwiningIntegral U haar s (flatBorelFamily p f ν) =
      flatBorelFamily p ψ (kpWeylParameter s ν) := by
    funext g
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
    rw [isFlatBorelFamily_flatBorelFamily p ψ _ _ _ ht]
    exact borelIntertwiningIntegral_eq_twist_kpStandardBorelIntertwiningOperator D σ hpowers s
      hOpen hπ hσ hf haar hhaar ν g ht
  rw [heq] at hI
  exact (mem_borelInducedLawSubmodule p U M hM ω' ψ).mpr
    ((flatBorelFamily_inducedLaw_iff D c σ U ω' (kpWeylParameter s ν) ψ).mp hI)

end Langlands.KazhdanPatterson
