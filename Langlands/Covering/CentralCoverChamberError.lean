import Langlands.Covering.CentralCoverChamberRemainder
import Langlands.Global.AdelicSiegelChamberHeight
import Langlands.Global.AdelicNormOneCuspidalFamilyRapidDecay
set_option quotPrecheck false

/-! # Uniform error from a maximal constant term on a lifted chamber -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set Topology
open scoped Classical CategoryTheory.MonObj ContDiff Manifold NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.Global Langlands.LinearAlgebra.RationalSpan
open Langlands.Automorphic.GroupSchemeFunctions
open AdelicGroupPoints InfiniteAdelicGroupPoints PositiveRealTorus AdelicSiegelFactors
open RepresentationGrowth StandardParabolicFamily WeightedSiegel

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts 𝓕 π σ)
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (rT : T₀ ⟶ 𝓕.T)
  {d N : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hG) (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "Δ" => simpleRelativeRoots 𝓕.i 𝓕.ν
local notation "aG" => positiveMap F G 𝓕.T 𝓕.i T₀ rT
local notation "u" => (fun (α : Δ) (a : intrinsicSubgroup F T₀) =>
  characterLog F T₀.toGrp a.val (rT ≫ α.val) / 2)
open Langlands.Analysis
set_option maxHeartbeats 2800000

/-- Uniform approximation by the maximal constant term at a largest root. -/
def HasBoundedChamberError (f : E → ℂ) (W : Set A) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (α : Δ) (x : chamberPoints u (aG).toMonoidHom π W),
    (∀ β, u β x.val.1 ≤ u α x.val.1) →
    ‖f x.val.2 - j.constantTerm (𝓕.omitSimpleRoot α.val) f x.val.2‖ ≤ B

/-- The error from the maximal constant term selected by a largest root is
bounded on the lifted positive chamber with any compact right factor. -/
theorem chamberPoints_error (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hsetup : IsSiegelAlgebraicSetup F G 𝓕.T 𝓕.i 𝓕.ν T₀ rT) (hN : 0 < N)
    (f : E → ℂ) (hf : IsSmoothFunction π f) (hfR : IsLeftInvariantUnder σ.range f)
    (R : ℝ) (hR : 0 ≤ R) (hg : ∀ D : AdelicEnvelopingAlgebra F G hG,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖coverEnvelopingValue hcalc hf D x‖ ≤ C * adelicHeight F G rho (π x) ^ R)
    (W : Set A) (hW : IsCompact W) :
    j.HasBoundedChamberError rT f W := by
  have hT₀ : IsSplitTorus T₀.toGrp := by
    obtain ⟨_, _, _, _, ht₀, _⟩ := hsetup.2.2.2.2.2.2.2.1
    exact ht₀.1.1
  have hspan : ratSpan (((fun a : characterLattice 𝓕.T => rT ≫ a) '' Δ) ∪ ∅) = ⊤ := by
    rw [Set.union_empty]
    exact ratSpan_restrict_simpleRelativeRoots_eq_top relativeRootNegation relativeCharacterRootComplement
      𝓕.connectedReductive hsetup
  obtain ⟨L,hL,hfL⟩ := hf.2.2
  obtain ⟨B,hB,hdec⟩ := j.chamberRemainder_decay rT hG hcalc rho hπ hσ hT₀ hN 𝓕.top ∅ hspan
    1 0 le_rfl {1} (π ⁻¹' W) isCompact_singleton (hπ.isProperMap.isCompact_preimage hW)
    (singleton_subset_iff.mpr (Submonoid.one_mem _)) (finite F G '' W)
    (hW.image (finite F G).continuous) L hL f hf hfR hfL R hR hg 0
  refine ⟨B,hB,fun α x hmax => ?_⟩
  let a := x.val.1
  let y := x.val.2
  obtain ⟨w,hw,he⟩ := x.property.2
  change π y = aG a * w at he
  have hpos (β : Δ) : 0 ≤ characterLog F T₀.toGrp a.val (rT ≫ β.val) := by
    have h : 0 ≤ characterLog F T₀.toGrp a.val (rT ≫ β.val) / 2 := x.property.1 β
    linarith only [h]
  have hch : a ∈ weakSimpleRootChamber F T₀ 𝓕.T rT G 𝓕.i 𝓕.ν 1 := by
    apply (mem_weakSimpleRootChamber_iff_log F T₀ 𝓕.T rT G 𝓕.i 𝓕.ν 1 a).mpr
    intro β hβ
    simpa only [Units.val_one,NNReal.coe_one,Real.log_one] using hpos ⟨β,hβ⟩
  obtain ⟨b,hb⟩ := hπ.surjective (aG a)
  let k := b⁻¹ * y
  have hk : k ∈ π ⁻¹' W := by
    change π (b⁻¹ * y) ∈ W
    rw [map_mul,map_inv,he,hb,inv_mul_cancel_left]
    exact hw
  have hy : 1 * b * k = y := by rw [one_mul]; exact mul_inv_cancel_left _ _
  have hfin : finite F G (π (1 * b * k)) ∈ finite F G '' W := by
    rw [hy,he,map_mul,finite_positiveMap F G 𝓕.T 𝓕.i T₀ rT hT₀,one_mul]
    exact mem_image_of_mem _ hw
  have hm : ∀ z, rootLog rT 𝓕.top a z ≤ rootLog rT 𝓕.top a (some α) := by
    rintro (_ | β)
    · exact hpos α
    · exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp (hmax β)
  have h := hdec 1 (by rw [map_one]; exact mem_singleton _) a hch (fun _ h => h.elim)
    (fun _ h => (h.2 h.1).elim) b hb k hk hfin (some α) hm
  rw [hy,pow_zero,mul_one] at h
  exact h

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
