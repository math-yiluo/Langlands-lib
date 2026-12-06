import Langlands.Global.AdelicCuspidalProductVanishing
import Langlands.Global.AdelicLeviConstantTermPairing
import Langlands.Global.AdelicLeviCuspFormMajorantProof
import Langlands.Global.AdelicNormOneCuspidalDecay

/-! # Continuity of the Levi pairing against a rapidly decreasing test -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
  AdelicGroupPoints RepresentationGrowth

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "jM" => fam.l J ≫ fam.p J
local notation "leviMap" => map F M G jM
local notation "Γ" => rationalNormOneSubgroup F M
local notation "Q" => NormOneRationalQuotient F M
local notation "ν" => normOneRationalQuotientHaarMeasure F M
local notation "H" => adelicHeight F G rho
local notation "ct" f => fam.constantTerm J (evaluate F G f)
private abbrev constantTermPairingIntegrand
    (f : ContinuousRationalFunctions F G) (ψ : AdelicGroupPoints F M → ℂ) (p : A × Q) : ℂ :=
  fam.leviPairingIntegrand J (ct f) p.1 ψ p.2

/-- Rapid decay on representatives of the norm-one Levi quotient gives a uniform
bound for the pairing integrand on compact sets of ambient parameters. The
pairing depends continuously on the ambient parameter. -/
def LeviPairingContinuityStatement : Prop :=
  0 < N → ∀ (f : ContinuousRationalFunctions F G) (ψ : AdelicGroupPoints F M → ℂ),
    Continuous ψ → IsLeftInvariantUnder F M (rationalSubgroup F M) ψ →
    HasModerateGrowthFunction F G rho (ct f) →
    HasRapidDecayOnNormOneRepresentatives (jM ≫ rho) ψ →
    Continuous (constantTermPairingIntegrand fam J f ψ) ∧
      (∀ s : Set A, IsCompact s → ∃ C : ℝ, 0 ≤ C ∧
        ∀ g ∈ s, ∀ q : Q, ‖constantTermPairingIntegrand fam J f ψ (g, q)‖ ≤ C) ∧
      Continuous (fun g => fam.leviPairing J (ct f) g ψ)

theorem leviPairingContinuity : fam.LeviPairingContinuityStatement J rho := by
  intro hN f ψ hψ hInv hGrowth hDecay
  let : IsFiniteMeasure ν :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive
      F M (fam.isCompatible J).levi.isConnectedReductive
  let paired := constantTermPairingIntegrand fam J f ψ
  have hJoint : Continuous paired := by
    rw [← (IsOpenQuotientMap.id.prodMap (LeftCosetSpace.isOpenQuotientMap_mk Γ)).continuous_comp_iff]
    have hRep (p : A × normOneSubgroup F M) :
        paired (p.1, LeftCosetSpace.mk Γ p.2) =
          (ct f) (leviMap p.2.val * p.1) * starRingEnd ℂ (ψ p.2.val) :=
      fam.leviPairingIntegrand_constantTerm_eq J ψ hInv p.1 f rfl
    exact (((fam.continuous_constantTerm J f).comp
        (((leviMap).continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
          continuous_fst)).mul
      (Complex.continuous_conj.comp (hψ.comp (continuous_subtype_val.comp continuous_snd)))).congr
      (fun p => (hRep p).symm)
  obtain ⟨C, r, hC, hr, hBound⟩ :=
    (hasModerateGrowthFunction_iff_hasHeightGrowth hN (ct f)).mp hGrowth
  obtain ⟨m, hm⟩ := exists_nat_ge r
  obtain ⟨D, hD, hDdec⟩ := hDecay m
  have hOne (x : A) : 1 ≤ H x := one_le_adelicHeight F G rho hN x
  have hNonneg (x : A) : 0 ≤ H x := zero_le_one.trans (hOne x)
  have hCompact (s : Set A) (hs : IsCompact s) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ g ∈ s, ∀ q : Q, ‖paired (g, q)‖ ≤ B := by
    obtain ⟨E, hE⟩ := (hs.image (continuous_adelicHeight F G rho hN)).bddAbove
    let R := max E 1
    have hR : 0 ≤ R := zero_le_one.trans (le_max_right _ _)
    refine ⟨C * R ^ r * D, mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hR r)) hD, ?_⟩
    intro g hg q
    obtain ⟨x, hx⟩ := LeftCosetSpace.mk_surjective Γ q
    obtain ⟨a, ha⟩ := hDdec x
    let z := rationalNormOne F M a * x
    have hz : LeftCosetSpace.mk Γ z = q :=
      (LeftCosetSpace.mk_subgroup_mul Γ ⟨_, ⟨a, rfl⟩⟩ x).trans hx
    have hDec : ‖ψ z.val‖ * H (leviMap z.val) ^ m ≤ D := by
      rw [adelicHeight_map_eq_adelicHeight_comp]
      exact ha
    rw [show paired (g, q) = (ct f) (leviMap z.val * g) * starRingEnd ℂ (ψ z.val) from
      fam.leviPairingIntegrand_constantTerm_eq J ψ hInv g f hz, norm_mul, Complex.norm_conj]
    have hgR : H g ≤ R := (hE ⟨g, hg, rfl⟩).trans (le_max_left _ _)
    have hMul : H (leviMap z.val * g) ≤ R * H (leviMap z.val) := by
      rw [mul_comm R]
      exact (adelicHeight_mul_le F G rho hN (leviMap z.val) g).trans
        (mul_le_mul_of_nonneg_left hgR (hNonneg _))
    have hPow : H (leviMap z.val) ^ r ≤ H (leviMap z.val) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (hOne _) hm
    calc
      ‖(ct f) (leviMap z.val * g)‖ * ‖ψ z.val‖
          ≤ C * H (leviMap z.val * g) ^ r * ‖ψ z.val‖ :=
        mul_le_mul_of_nonneg_right (hBound _) (norm_nonneg _)
      _ ≤ C * (R * H (leviMap z.val)) ^ r * ‖ψ z.val‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hNonneg _) hMul hr) hC) (norm_nonneg _)
      _ = C * R ^ r * (‖ψ z.val‖ * H (leviMap z.val) ^ r) := by
        rw [Real.mul_rpow hR (hNonneg _)]
        ring
      _ ≤ C * R ^ r * (‖ψ z.val‖ * H (leviMap z.val) ^ m) := by gcongr
      _ ≤ C * R ^ r * D :=
        mul_le_mul_of_nonneg_left hDec (mul_nonneg hC (Real.rpow_nonneg hR r))
  refine ⟨hJoint, hCompact, continuous_iff_continuousAt.mpr fun g => ?_⟩
  obtain ⟨s, hs, hsg⟩ := exists_compact_mem_nhds g
  obtain ⟨B, -, hB⟩ := hCompact s hs
  apply continuousAt_of_dominated (bound := fun _ : Q => B)
  · exact Eventually.of_forall fun x =>
      (hJoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hsg] with x hx
    exact Eventually.of_forall (hB x hx)
  · exact integrable_const B
  · exact Eventually.of_forall fun q =>
      (hJoint.comp (continuous_id.prodMk continuous_const)).continuousAt

end Langlands.Global.StandardParabolicFamily
