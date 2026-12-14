import Langlands.Covering.KazhdanPatterson.SphericalCellTransfer
import Langlands.Covering.KazhdanPatterson.KPStandardCosetGeneration
import Langlands.Covering.KazhdanPatterson.KPPowerCosetDetermination

/-! # Determination by the standard spherical tests of a tame cover -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2400000

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open Hecke.HeckeAlgebra.Corner

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)

local notation "Z" => Subgroup.center σ.Extension
local notation "ι" => Subgroup.subtype (Subgroup.center σ.Extension)
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

include hϖ in
theorem kpStandardTuple_dominant (i : Fin (r + 2)) :
    Monotone fun j => absF (kpStandardTuple r ϖ i j : F) := by
  have h : (ϖ : F) ≤ᵥ 1 := by
    rw [Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation F), map_one]
    exact hϖ.1.le
  intro x y hxy
  dsimp only [kpStandardTuple]
  split <;> split
  · exact le_rfl
  · exact LocalField.residueNormalizedAbsoluteValue_le_of_vle F h
  · omega
  · exact le_rfl

section Transfer

variable [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [T2Space σ.Extension]
  [LocallyCompactSpace σ.Extension] [TotallyDisconnectedSpace σ.Extension]
  [MeasurableSpace σ.Extension] [BorelSpace σ.Extension] (μ : Measure σ.Extension) [μ.IsHaarMeasure]
  (K : OpenSubgroup σ.Extension) (hK : IsCompact (K : Set σ.Extension))
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ σ.Extension V) (τ : Representation ℂ σ.Extension W)
  (ha : IsAdmissible ρ) (da : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)
  (hb : IsAdmissible τ) (db : Module.finrank ℂ (fixedVectors τ K.toSubgroup) = 1)

local notation "α" => kpSphericalCornerCharacter μ ρ ha K hK da
local notation "β" => kpSphericalCornerCharacter μ τ hb K hK db
local notation "Y" => doubleCoset K hK μ
local notation "stdTest" => kpCoverStandardTest σ μ K hK ϖ

omit [NeZero n] [LocallyCompactSpace σ.Extension] [TotallyDisconnectedSpace σ.Extension] in
theorem kpPowerCosetValue_standard {u v : Hecke.HeckeAlgebra.Corner μ K hK →ₐ[ℂ] ℂ}
    (he : ∀ i, u (stdTest i) = v (stdTest i)) (i : Fin (r + 2)) :
    kpPowerCosetValue μ K hK u (kpStandardTuple r ϖ i) =
      kpPowerCosetValue μ K hK v (kpStandardTuple r ϖ i) := by
  have h := he i
  simp only [kpCoverStandardTest, map_smul, smul_eq_mul] at h
  exact mul_left_cancel₀ (div_ne_zero (kpDiagonalHalfModulus_ne_zero _)
    (kpDiagonalHalfModulus_ne_zero _)) h

omit [NeZero n] in
include hϖ in
/-- With a common central character, spherical transfer and linear generation
propagate equality of standard scalars to all power diagonals. -/
theorem kpPowerCosetValue_eq_of_standard (hgen : HasKPStandardGenerators F r ϖ)
    (hKD : K.toSubgroup = D.lift.range) {ω : Z →* ℂˣ} {χ : Fˣ →* ℂˣ}
    (ht : HasKPSphericalTransfer σ D ω χ)
    (hρ : ∀ z v, ρ (ι z) v = (ω z : ℂ) • v) (hτ : ∀ z v, τ (ι z) v = (ω z : ℂ) • v)
    (he : ∀ i, α (stdTest i) = β (stdTest i)) (a : Fin (r + 1) → Fˣ) :
    kpPowerCosetValue μ K hK α a = kpPowerCosetValue μ K hK β a := by
  have := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
  have : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
  obtain ⟨U, hU, ν, hν, hUK, hg⟩ := hgen
  obtain ⟨hlin, hcov, _, _, T, hT, hbij, hconv⟩ := ht
  have htr : IsSphericalCellTransfer U.toSubgroup scalar χ K.toSubgroup ι ω T := by
    rw [hUK, hKD]
    exact ⟨hbij.1, hbij.2.2, hconv⟩
  have hz : ∀ z g, Commute (ι z) g := fun z g => (Subgroup.mem_center_iff.mp z.property g).symm
  have hcell (g) (hg' : g ∈ kpStandardDiagonals r ϖ) :
      ∃ (b : Fin (r + 1) → Fˣ), g = diagonalUnits b ∧ (Monotone fun i => absF (b i : F)) ∧
        kpPowerCosetValue μ K hK α b = kpPowerCosetValue μ K hK β b := by
    rcases hg' with h | ⟨i, rfl⟩
    · refine ⟨fun _ => ϖ⁻¹, h.trans (diagonalUnits_const_eq_scalar _).symm, monotone_const, ?_⟩
      have hA (x : rootsOfUnity n F) : x ^ n = 1 := Subtype.ext x.property
      rw [kpPowerCosetValue_const hA μ K hK α (kpSphericalCornerCharacter_central μ K hK hz ρ ha da hρ),
        kpPowerCosetValue_const hA μ K hK β (kpSphericalCornerCharacter_central μ K hK hz τ hb db hτ)]
    · exact ⟨_, rfl, kpStandardTuple_dominant hϖ i, kpPowerCosetValue_standard μ K hK he i⟩
  obtain ⟨φ, hφ⟩ := hcov a
  refine IsSphericalCellTransfer.corner_eq U hU ν (fun z g => Matrix.GeneralLinearGroup.scalar_commute z g)
    K hK μ hz ρ hρ τ hτ ha da hb db htr (one_mem_kpStandardDiagonals r ϖ) hg ?_
    (f := φ) (a := (kpDiagonalHalfModulus F (a ^ n) : ℂ)) ?_ (kpDiagonalHalfModulus_ne_zero _)
  · intro g hm
    obtain ⟨b, rfl, hd, heq⟩ := hcell g hm
    obtain ⟨ψ, hψ⟩ := hlin b
    obtain ⟨θ, hθ⟩ := hcov b
    refine ⟨ψ, _, _, _, kpDiagonalHalfModulus_ne_zero b, kpDiagonalHalfModulus_ne_zero (b ^ n),
      ?_, ?_, heq⟩
    · rw [hUK]; exact hψ
    · rw [hKD, hT b ψ θ (fun _ _ hij => hd hij) hψ hθ]; exact hθ
  · rw [hKD]; exact hφ

end Transfer

variable (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty) (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (r + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hgcd : Int.gcd (n : ℤ) (((r + 1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1)

/-- Restriction of a central character to the scalar uniformizer power. -/
def kpCentralUniformizerValue (ω : Z →* ℂˣ) (ϖ : Fˣ) : ℂˣ :=
  ω ⟨scalarPowerLift σ n ϖ, scalarPowerLift_mem_center σ n hA ϖ⟩

include hϖ hD hζ hH hσ hgcd hA in
theorem kpCentralCharacter_ext {χ ψ : Z →* ℂˣ}
    (hχ : ∀ z : Z, z.val ∈ D.lift.range → χ z = 1)
    (hψ : ∀ z : Z, z.val ∈ D.lift.range → ψ z = 1)
    (hε : ∀ a, χ ⟨inl σ a, σ.inl_mem_center a⟩ = ψ ⟨inl σ a, σ.inl_mem_center a⟩)
    (he : kpCentralUniformizerValue hA χ ϖ = kpCentralUniformizerValue hA ψ ϖ) : χ = ψ := by
  let α := kpScalarPowerCharacter σ hA hσ χ
  let β := kpScalarPowerCharacter σ hA hσ ψ
  have hv : α ϖ = β ϖ := he
  have hall (a : Fˣ) : α a = β a := by
    obtain ⟨l, u, hu, rfl⟩ := exists_zpow_mul_unit hϖ a
    have hs : scalar u ∈ Conductor.integralSubgroup (FML.ringOfIntegers F) r := by
      rw [integralSubgroup_eq_entrywise, ← diagonalUnits_const_eq_scalar]
      exact (diagonalUnits_mem_integralSubgroup_iff _).mpr fun _ =>
        (Valuation.mem_unitGroup_iff F (ValuativeRel.valuation F) u).mpr hu
    rw [map_mul, map_mul, map_zpow, map_zpow, hv,
      kpSphericalLinearCharacter_unramified hD hA χ α hχ (fun _ => rfl) u hs,
      kpSphericalLinearCharacter_unramified hD hA ψ β hψ (fun _ => rfl) u hs]
  ext1 z
  obtain ⟨a, ha⟩ := kpCenter_eq_inl_mul_scalarPower (hn := hn) hζ hA H c hH hσ hgcd z
  let x : Z := ⟨inl σ z.val.left, σ.inl_mem_center _⟩
  let y : Z := ⟨scalarPowerLift σ n a, scalarPowerLift_mem_center σ n hA a⟩
  have hx : χ x = ψ x := hε _
  have hy : χ y = ψ y := hall a
  rw [show z = x * y from Subtype.ext ha, map_mul, map_mul, hx, hy]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ σ.Extension V) (τ : Representation ℂ σ.Extension W)

include hϖ hζ hH hσ hn1 hA hgcd in
/-- The finite standard system detects equivalence on genuine spherical
irreducibles under the rank and twist coprimality condition. -/
theorem equiv_of_kpCoverStandardParameter (hgen : HasKPStandardGenerators F r ϖ) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (ha : IsAdmissible ρ) (hb : IsAdmissible τ),
    ρ.IsIrreducible → τ.IsIrreducible →
    (∀ a v, ρ (inl σ a) v = (ε.val a : ℂ) • v) →
    (∀ a v, τ (inl σ a) v = (ε.val a : ℂ) • v) →
    let K := kpLiftOpenSubgroup σ D
    let hK := isCompact_kpLiftOpenSubgroup hD
    ∀ (da : Module.finrank ℂ (fixedVectors ρ D.lift.range) = 1)
      (db : Module.finrank ℂ (fixedVectors τ D.lift.range) = 1)
      {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p),
    kpCoverStandardParameter σ μ K hK ϖ ρ ha da E =
      kpCoverStandardParameter σ μ K hK ϖ τ hb db E → Nonempty (ρ.Equiv τ) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro _ _ μ _ ha hb hi hj hρ hτ K hK da db p hp E heq
  let α := kpSphericalCornerCharacter μ ρ ha K hK da
  let β := kpSphericalCornerCharacter μ τ hb K hK db
  have he (i) : α (kpCoverStandardTest σ μ K hK ϖ i) = β (kpCoverStandardTest σ μ K hK ϖ i) := by
    unfold α β
    rw [← kpCoverStandardParameter_spec σ μ K hK ϖ ρ ha da E, heq,
      kpCoverStandardParameter_spec σ μ K hK ϖ τ hb db E]
  obtain ⟨χ, _, hχ⟩ := (admissibleSchur_centralCharacter ρ ha hi).exists
  obtain ⟨ψ, _, hψ⟩ := (admissibleSchur_centralCharacter τ hb hj).exists
  have : Nontrivial (fixedVectors ρ D.lift.range) := Module.nontrivial_of_finrank_eq_succ da
  have : Nontrivial (fixedVectors τ D.lift.range) := Module.nontrivial_of_finrank_eq_succ db
  obtain ⟨x, hx⟩ := exists_ne (0 : fixedVectors ρ D.lift.range)
  obtain ⟨y, hy⟩ := exists_ne (0 : fixedVectors τ D.lift.range)
  have hx' : (x : V) ≠ 0 := fun h => hx (Subtype.ext h)
  have hy' : (y : W) ≠ 0 := fun h => hy (Subtype.ext h)
  have hε (a) : χ ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a :=
    Units.ext (smul_left_injective ℂ hx' ((hχ _ x).symm.trans (hρ a x)))
  have hε' (a) : ψ ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a :=
    Units.ext (smul_left_injective ℂ hy' ((hψ _ y).symm.trans (hτ a y)))
  have hu (z : Z) (hz : z.val ∈ D.lift.range) : χ z = 1 :=
    Units.ext (smul_left_injective ℂ hx' ((hχ z x).symm.trans
      ((show ρ z.val x = x from x.property ⟨_, hz⟩).trans (one_smul ℂ (x : V)).symm)))
  have hu' (z : Z) (hz : z.val ∈ D.lift.range) : ψ z = 1 :=
    Units.ext (smul_left_injective ℂ hy' ((hψ z y).symm.trans
      ((show τ z.val y = y from y.property ⟨_, hz⟩).trans (one_smul ℂ (y : W)).symm)))
  have hz : ∀ z g, Commute (ι z) g := fun z g => (Subgroup.mem_center_iff.mp z.property g).symm
  have hec : χ = ψ := by
    apply kpCentralCharacter_ext hϖ hD hζ hA H c hH hσ hgcd hu hu'
      (fun a => (hε a).trans (hε' a).symm)
    let z : Z := ⟨scalarPowerLift σ n ϖ, scalarPowerLift_mem_center σ n hA ϖ⟩
    have hlast := he (Fin.last (r + 1))
    rw [kpCoverStandardTest_last] at hlast
    exact Units.ext ((kpSphericalCornerCharacter_central μ K hK hz ρ ha da hχ z).symm.trans
      (hlast.trans (kpSphericalCornerCharacter_central μ K hK hz τ hb db hψ z)))
  subst ψ
  have ht := kpSphericalPositiveTransfer hD hζ hn1 hA H c hH hσ ε χ
    (kpScalarPowerCharacter σ hA hσ χ) hε hu (fun _ => rfl)
  exact equiv_of_kpPowerCosetValue hD hζ hn1 hA H c hH hσ ε hgcd ρ τ μ ha hb hi hj hρ hτ da db
    (kpPowerCosetValue_eq_of_standard hϖ μ K hK ρ τ ha da hb db hgen rfl ht hχ hψ he)

end Langlands.KazhdanPatterson
