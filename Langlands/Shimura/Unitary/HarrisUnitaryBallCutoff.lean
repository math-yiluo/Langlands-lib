import Langlands.Analysis.Local.QuotientTopology
import Langlands.Shimura.Unitary.HarrisUnitaryDomainGeometry
import Langlands.Analysis.SmoothProperActionCutoff
import Langlands.Group.StarPolarIwasawa
import Langlands.Shimura.Unitary.HarrisUnitaryBall
import Mathlib.Topology.DiscreteSubset

/-! # Proper discontinuity and smooth cutoffs on the negative-line ball -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix.Norms.Operator Pointwise

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Analysis Langlands.QuotientIntegration

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "V" => (Fin r → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "K" => harrisUnitaryCompact (r + 1) I d
local notation "J" => signatureMatrix (r + 1) r
local notation "σ" => harrisArchimedeanInvolution (r + 1) I d
local notation "X" => HarrisNegativeBall r
local notation "b" => harrisBallOrigin r

variable (Δ : Subgroup (HarrisUnitaryGroup (r + 1) I d))

/-- Every discrete subgroup of the norm-one group acts properly discontinuously on the ball. -/
theorem properlyDiscontinuousSMul_harrisBall [DiscreteTopology Δ] :
    ProperlyDiscontinuousSMul Δ X := by
  let s := harrisBallSection I d (r := r)
  have hs : Continuous s := continuous_harrisBallSection
  have hΔ : IsClosed (Δ : Set G) := Subgroup.isClosed_of_discreteTopology
  have hcl :=
    hΔ.tendsto_coe_cofinite_of_isDiscrete (show IsDiscrete (Δ : Set G) from ⟨inferInstance⟩)
  have : ProperlyDiscontinuousSMul Δ G := Δ.properlyDiscontinuousSMul_of_tendsto_cofinite hcl
  refine ⟨fun {C D} hC hD => ?_⟩
  have hf : {γ : Δ | ((γ • ·) '' (s '' C) ∩ ((s '' D) * (K : Set G))).Nonempty}.Finite :=
    finite_disjoint_inter_image (hC.image hs) ((hD.image hs).mul isCompact_harrisUnitaryCompact)
  apply hf.subset
  rintro γ ⟨y, ⟨x, hx, rfl⟩, hy⟩
  let y : X := γ • x
  let k : G := (s y)⁻¹ * (γ : G) * s x
  have hk : k ∈ K := by
    rw [harrisUnitaryCompact_eq_ballStabilizer, MulAction.mem_stabilizer_iff]
    change ((s y)⁻¹ * (γ : G) * s x) • b = b
    rw [mul_smul, harrisBallSection_smul_origin, mul_smul]
    change (s y)⁻¹ • y = b
    calc
      (s y)⁻¹ • y = (s y)⁻¹ • (s y • b) :=
        congrArg ((s y)⁻¹ • ·) (harrisBallSection_smul_origin y).symm
      _ = b := inv_smul_smul _ _
  refine ⟨(γ : G) * s x, ⟨s x, mem_image_of_mem s hx, rfl⟩, ?_⟩
  exact ⟨s y, mem_image_of_mem s hy, k, hk, by simp [k, mul_assoc]⟩

private theorem exists_isCompact_leftQuotient_cover [DiscreteTopology Δ]
    [CompactSpace (LeftQuotient Δ)] :
    ∃ D : Set G, IsCompact D ∧ leftQuotientMap Δ '' D = univ := by
  have := locallyCompactSpace_harrisUnitaryGroup (n := r + 1) (I := I) (d := d)
  exact leftQuotient_exists_isCompact_image Δ Subgroup.isClosed_of_discreteTopology isCompact_univ

omit [Fintype I] in
private theorem exists_mul_inv_mem_of_cover {D : Set G}
    (hq : leftQuotientMap Δ '' D = univ) (g₀ : G) : ∃ g ∈ D, g * g₀⁻¹ ∈ Δ := by
  obtain ⟨g, hg, he⟩ : leftQuotientMap Δ g₀ ∈ leftQuotientMap Δ '' D := by
    rw [hq]; exact mem_univ _
  refine ⟨g, hg, ?_⟩
  have hr : QuotientGroup.rightRel Δ g₀ g := Quotient.exact he.symm
  exact QuotientGroup.rightRel_apply.mp hr

omit [Fintype I] in
private theorem harrisBallSection_inv_smul (x : X) : (harrisBallSection I d x)⁻¹ • x = b := by
  calc
    (harrisBallSection I d x)⁻¹ • x =
        (harrisBallSection I d x)⁻¹ • (harrisBallSection I d x • b) := by
      rw [harrisBallSection_smul_origin]
    _ = b := inv_smul_smul _ _

omit [Fintype I] in
private theorem mk_smul_eq_smul_origin (x : X) (g : G)
    (hΔ : g * (harrisBallSection I d x)⁻¹ ∈ Δ) :
    (⟨g * (harrisBallSection I d x)⁻¹, hΔ⟩ : Δ) • x = g • b := by
  rw [Subgroup.mk_smul, mul_smul, harrisBallSection_inv_smul]

private theorem continuous_smul_harrisBallOrigin : Continuous (fun g : G => g • b) := by
  have hp : Continuous (fun g : G => (g, b)) := continuous_id.prodMk continuous_const
  have h := (continuous_harrisBallAction (r := r) (I := I) (d := d)).comp hp
  exact h

omit [Fintype I] in
private theorem exists_smul_mem_image_of_cover {D : Set G}
    (hq : leftQuotientMap Δ '' D = univ) (x : X) :
    ∃ γ : Δ, γ • x ∈ (fun g : G => g • b) '' D := by
  obtain ⟨g, hg, hΔ⟩ := exists_mul_inv_mem_of_cover Δ hq (harrisBallSection I d x)
  refine ⟨⟨_, hΔ⟩, ?_⟩
  rw [mk_smul_eq_smul_origin Δ x g hΔ]
  exact mem_image_of_mem _ hg

/-- A compact left quotient gives a compact set of ball points meeting every subgroup orbit. -/
theorem exists_isCompact_harrisBall_orbit_cover [DiscreteTopology Δ]
    [CompactSpace (LeftQuotient Δ)] :
    ∃ C : Set X, IsCompact C ∧ ∀ x : X, ∃ γ : Δ, γ • x ∈ C := by
  obtain ⟨D, hD, hq⟩ := exists_isCompact_leftQuotient_cover Δ
  exact ⟨_, hD.image continuous_smul_harrisBallOrigin, exists_smul_mem_image_of_cover Δ hq⟩

/-- The discrete cocompact action on the ball admits smooth normalized orbit weights. -/
theorem nonempty_harrisBallOrbitCutoff [DiscreteTopology Δ] [CompactSpace (LeftQuotient Δ)] :
    Nonempty (SmoothOrbitCutoff Δ (harrisNegativeBallSet r)) := by
  have := properlyDiscontinuousSMul_harrisBall Δ
  obtain ⟨C, hC, hcover⟩ := exists_isCompact_harrisBall_orbit_cover Δ
  let φ (γ : Δ) (z : V) := harrisBallCoordinates (harrisUnitaryMatrix γ.val d, z)
  apply nonempty_smoothOrbitCutoff (isOpen_harrisNegativeBallSet r) φ _ (fun _ _ => rfl) C hC hcover
  intro γ
  exact contDiffOn_harrisBallCoordinates.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun z hz => harrisBallAction_mem_coordinateDomain γ.val ⟨z, hz⟩

end Langlands.Shimura
