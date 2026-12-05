import Langlands.Automorphic.GeneralLinearCuspidalDatumProfileHeightBand
import Langlands.Global.AdelicParabolicHeightBandCosetBound
import Langlands.Global.AdelicParabolicPacketUnfolding
import Langlands.Global.LeftCosetPeriodizationSquareIntegrable
import Langlands.GroupScheme.Chevalley.ActualLineStabilizer

/-! # Counting the rational cosets supporting a compact cuspidal datum profile -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints LeftCosetSpace

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))}
  (p : P ⟶ G)

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "Γ₀" => rationalSubgroup F G
local notation "Λ" => parabolicRationalNormOneSubgroup p
local notation "C" => EisensteinConstantTerm.AmbientCosets Γ Λ

/-- Nonnegative periodization commutes with restriction to the norm-one group. -/
theorem nonnegativePeriodization_parabolic_normOne (f : A → ℝ≥0∞)
    (hf : ∀ l ∈ rationalImage F p, ∀ x, f (l * x) = f x) (g : A₁) :
    nonnegativePeriodization Λ Γ (fun x => f x.val) g =
      nonnegativePeriodization (rationalImage F p) Γ₀ f g.val := by
  let e := normOneParabolicRationalCosetsEquiv (F := F) p
  let i := rationalNormOneSubgroupInclusion F G
  unfold nonnegativePeriodization
  rw [rationalImage_eq_map]
  change (∑' c : C, f ((c.out : Γ).val * g).val) =
    ∑' c : ParabolicRationalCosets F p, f ((c.out : Γ₀).val * g.val)
  rw [← e.tsum_eq]
  refine tsum_congr fun c => ?_
  have hmk : Quotient.mk (QuotientGroup.rightRel (parabolicRationalSubgroup F p)) (i c.out) =
      e c := by
    change e (Quotient.mk _ c.out) = e c
    rw [Quotient.out_eq]
  let v : Γ₀ := (e c).out * (i c.out)⁻¹
  have hv : v ∈ parabolicRationalSubgroup F p :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (hmk.trans (Quotient.out_eq _).symm))
  have hvP : v.val ∈ rationalImage F p := by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hv
    exact ⟨a, ha⟩
  have he : ((e c).out : Γ₀).val * g.val = v.val * ((c.out : Γ).val * g).val := by
    change ((e c).out : Γ₀).val * g.val = v.val * ((i c.out).val * g.val)
    simp only [v, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [he, hf v.val hvP]

end Langlands.Global

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  AdelicGroupPoints AdelicBlockEisensteinGeometry GeneralLinearGroupPoints
  GeneralLinearStandardFamily RepresentationGrowth LeftCosetSpace

variable {F : Type} [Field F] [NumberField F] {n k : ℕ} (d : Fin k → ℕ)
  (hd : ∑ j, (d j + 1) = n)

local notation "GLG" => groupScheme (Fin n) (CommRingCat.of F)
local notation "fam" => family F n
local notation "J" => blockIndex F n (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "p" => StandardParabolicFamily.p (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "K" => standardCompactPoints F n
local notation "A" => AdelicGroupPoints F GLG
local notation "A₁" => normOneSubgroup F GLG

private local instance profileCosetGLAffine : IsAffine (GLG).X.left :=
  isAffine_groupScheme (Fin n) _
private local instance profileCosetGLFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable {N : ℕ}

/-- A compact set of projected heights on the norm-one group lies in a rationally
invariant band whose rational coset count is bounded by an ambient height power. -/
def CuspidalDatumProfileCosetCountStatement
    (rho : MatrixRepresentation GLG (Fin N)) : Prop :=
  ∀ C : Set (Fin k → ℝ), IsCompact C →
    ∃ (B : Set A) (D e : ℝ), MeasurableSet B ∧ 0 ≤ D ∧ 0 ≤ e ∧
      (∀ l ∈ rationalImage F p, ∀ x, l * x ∈ B ↔ x ∈ B) ∧
      (∀ g : A₁,
        cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F n g.val)) ∈ C →
          g.val ∈ B) ∧
      ∀ g : A, nonnegativePeriodization (rationalImage F p) (rationalSubgroup F GLG)
        (B.indicator fun _ => 1) g ≤ ENNReal.ofReal (D * adelicHeight F GLG rho g ^ e)

theorem cuspidalDatumProfileCosetCount (rho : MatrixRepresentation GLG (Fin N))
    (hN : 0 < N) (hrho : IsClosedSubgroup rho) :
    CuspidalDatumProfileCosetCountStatement d hd rho := by
  classical
  intro C hC
  have hK : IsIwasawaCompact p K := isIwasawaCompact_p F n J
  obtain ⟨Nσ, j, σ, hstab⟩ :=
    Chevalley.exists_line_stabilizer F GLG P p ((fam).isCompatible J).parabolic.isClosedSubgroup
  have hcount :=
    Langlands.Global.IsIwasawaCompact.parabolicHeightBandCosetBound hK rho hN hrho σ j hstab
  obtain ⟨χ, hχ⟩ := ParabolicHeightBandCosetBoundStatement.exists_tsum_indicator_le
    hK rho hcount hN
  obtain ⟨L, hL⟩ := cuspidalDatumProfileHeightBand d hd hK χ C hC
  obtain ⟨e, D, he, hD, hNBound⟩ := hχ L
  let B : Set A := {g | L ≤ hK.height g χ}
  have hcont : Continuous fun g => hK.height g χ :=
    (continuous_dualEval F P χ).comp hK.continuous_height
  refine ⟨B, D, e, (isClosed_le continuous_const hcont).measurableSet, hD, he, ?_, hL, ?_⟩
  · intro z hz x
    obtain ⟨q, rfl⟩ := hz
    change L ≤ hK.height (map F P GLG p (rational F P q) * x) χ ↔ L ≤ hK.height x χ
    rw [hK.height_rational_mul]
  · intro g
    unfold nonnegativePeriodization
    rw [rationalImage_eq_map]
    change (∑' c : ParabolicRationalCosets F p,
      B.indicator (fun _ => 1) ((c.out : rationalSubgroup F GLG).val * g)) ≤ _
    simpa only [B, Set.indicator, Set.mem_ofPred_eq] using hNBound g

end Langlands.Automorphic.DiscreteHeckeIsolation
