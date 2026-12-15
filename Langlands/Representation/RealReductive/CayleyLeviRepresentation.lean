import Langlands.Representation.RealReductive.CentralInvolutionInduction
import Langlands.Representation.RealReductive.CayleyLeviInducedCharacter
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsProof

/-! # The full Levi representation attached to a connected representation and a sign -/
noncomputable section
set_option autoImplicit false
open Langlands.Archimedean MeasureTheory
open scoped InnerProductSpace Classical

namespace Langlands.RealReductive
universe u v w
namespace HilbertRepresentation
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
  (σ : HilbertRepresentation.{v,w} H) {c : G} {a : ℂ}
  (hc : c ∈ Subgroup.center G) (hc₂ : c ^ 2 = 1) (ha₂ : a ^ 2 = 1)
  (hcompat : ∀ h : c ∈ H, ∀ x, σ.action ⟨c,h⟩ x = a • x) (hH : IsOpen (H : Set G))
  (μ : Measure G) [μ.IsMulRightInvariant]

include hH in
theorem memLp_involutionOperator (c : G) (a : ℂ) (x y : σ.Space)
    (h : MemLp (fun t => ⟪x, σ.action t y⟫_ℂ) 2 (μ.comap (Subtype.val : H → G))) :
    MemLp (fun g => ⟪x, involutionOperator H σ c a g y⟫_ℂ) 2 μ := by
  let f (g : G) := ⟪x, involutionOperator H σ c a g y⟫_ℂ
  have he : MeasurableEmbedding (Subtype.val : H → G) :=
    hH.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hf : MemLp f 2 (μ.restrict (H : Set G)) := by
    rw [← show Set.range (Subtype.val : H → G) = (H : Set G) from Subtype.range_val,
      ← he.map_comap, he.memLp_map_measure_iff]
    have hcomp : f ∘ (Subtype.val : H → G) = fun t => ⟪x, σ.action t y⟫_ℂ := by
      funext t
      simp [f, involutionOperator, t.property]
    rwa [hcomp]
  let F := (H : Set G).indicator f
  have hF : MemLp F 2 μ := (memLp_indicator_iff_restrict hH.measurableSet.nullMeasurableSet).mpr hf
  have hsum : f = F + (H : Set G)ᶜ.indicator (fun g => a * F (g * c)) := by
    funext g
    by_cases hg : g ∈ H
    · simp [F, hg]
    by_cases hgc : g * c ∈ H <;>
      simp [F, f, involutionOperator, hg, hgc, smul_apply]
  change MemLp f 2 μ
  rw [hsum]
  exact hF.add (((hF.comp_measurePreserving (measurePreserving_mul_right μ c)).const_mul a).indicator
    hH.measurableSet.compl.nullMeasurableSet)

local notation "U" => (H ⊔ Subgroup.zpowers c : Subgroup G)
local notation "τ" => centralInvolutionExtension H σ hc hc₂ ha₂ hcompat hH
local notation "δ" => centralInvolutionInduction H σ hc hc₂ ha₂ hcompat hH

variable [(H ⊔ Subgroup.zpowers c : Subgroup G).Normal]
  [Fintype (G ⧸ (H ⊔ Subgroup.zpowers c : Subgroup G))] [μ.IsMulLeftInvariant]

theorem memLp_centralInvolutionInduction
    (h : ∀ x y, MemLp (fun t => ⟪x, σ.action t y⟫_ℂ) 2 (μ.comap (Subtype.val : H → G)))
    (x y : (δ).Space) : MemLp (fun g => ⟪x, (δ).action g y⟫_ℂ) 2 μ := by
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  have ho := isOpen_sup_zpowers H hH c
  have he : MeasurableEmbedding (Subtype.val : U → G) :=
    ho.isOpenEmbedding_subtypeVal.measurableEmbedding
  refine memLp_coefficient_of_finiteIndexInducedEmbedding U τ ho μ ?_
    (centralInvolutionInductionEquiv H σ hc hc₂ ha₂ hcompat hH).toLinearIsometry
    (centralInvolutionInductionEquiv_intertwines H σ hc hc₂ ha₂ hcompat hH) x y
  intro z w
  have hz := (memLp_involutionOperator H σ hH μ c a z w (h z w)).restrict (Set.range (Subtype.val : U → G))
  rw [← he.map_comap, he.memLp_map_measure_iff] at hz
  exact hz

end HilbertRepresentation

namespace RealReductiveGroup
open HilbertRepresentation
open MeasureTheory.Measure
attribute [local instance] connectedComponentNormal
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

section
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "D" => RealReductiveGroup.identityComponent R

theorem component_zeroGroup_top_of_lieSplitComponent_eq_bot (hs : R.lieSplitComponent = ⊥) :
    (D).zeroGroup = ⊤ := by
  have h : (D).lieSplitComponent = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [R.finrank_identityComponent_lieSplitComponent, hs, finrank_bot]
  refine eq_top_iff.mpr fun g _ =>
    (D).connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot h ?_
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  change g ∈ connectedComponent (1 : H)
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

variable [MeasurableSpace G] [BorelSpace G] (h₀ : R.zeroGroup = ⊤)
  (hs : R.lieSplitComponent = ⊥) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
  (σ : HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne G))
  {c : G} {a : ℂ} (hc : c ∈ Subgroup.center G) (hc₂ : c ^ 2 = 1) (ha₂ : a ^ 2 = 1)
  (hcompat : ∀ h : c ∈ Subgroup.connectedComponentOfOne G, ∀ x, σ.action ⟨c,h⟩ x = a • x)
  [(Subgroup.connectedComponentOfOne G ⊔ Subgroup.zpowers c : Subgroup G).Normal]
  [Fintype (G ⧸ (Subgroup.connectedComponentOfOne G ⊔ Subgroup.zpowers c : Subgroup G))]
local notation "U" => (H ⊔ Subgroup.zpowers c : Subgroup G)
local notation "δ" => centralInvolutionInduction H σ hc hc₂ ha₂ hcompat R.isOpen_connectedComponentOfOne

include hs in
set_option maxHeartbeats 1400000 in
theorem isIrreducibleDiscreteSeries_centralInvolutionInduction
    (hi : σ.IsIrreducible) (hd : IsDiscreteSeries D σ (R.componentSliceMeasure h₀ μ))
    (hsep : ∀ g ∉ U, ∀ T : σ.Space →L[ℂ] σ.Space,
      (∀ (h : H) x, T (σ.action h x) = σ.action (MulAut.conjNormal g h) (T x)) → T = 0) :
    R.IsIrreducibleDiscreteSeries δ := by
  let := R.secondCountableTopology
  let e := R.fullSliceEquiv h₀
  let m := μ.map e
  let : IsHaarMeasure m := e.isHaarMeasure_map μ
  let : IsMulRightInvariant m := R.isMulRightInvariant_haar m
  let mH := m.comap (Subgroup.subtype H)
  have hμ : mH.IsHaarMeasure := Measure.IsHaarMeasure.comap
    (f := Subgroup.subtype H) (mH := inferInstance) m
    R.isOpen_connectedComponentOfOne.isOpenEmbedding_subtypeVal
  obtain ⟨hu, hcoeff⟩ := (discreteSeriesHilbertCoefficients D inferInstance
    (R.component_zeroGroup_top_of_lieSplitComponent_eq_bot hs) mH hμ σ hi).mp hd
  have hunit : (δ).IsUnitary := centralInvolutionInduction_unitary H σ hc hc₂ ha₂ hcompat
    R.isOpen_connectedComponentOfOne hu
  have hirr : (δ).IsIrreducible := centralInvolutionInduction_irreducible H σ hc hc₂ ha₂ hcompat
    R.isOpen_connectedComponentOfOne hu hi hsep
  refine ⟨hirr, R.isAdmissible_of_isIrreducible_isUnitary δ hirr hunit, inferInstance,
    inferInstance, μ, inferInstance, fun g x y => hunit g.val x y, fun x _ y _ => ?_⟩
  have he : MeasurePreserving e μ m := ⟨e.continuous.measurable, rfl⟩
  exact (memLp_centralInvolutionInduction H σ hc hc₂ ha₂ hcompat
    R.isOpen_connectedComponentOfOne m hcoeff x y).comp_measurePreserving he

end

namespace RealCartanRootTriple
attribute [local instance] wallLeviExtension_normal
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R} {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  [qF : Fintype (Q.zeroLeviSubgroup ⧸ P.wallLeviExtension hh ht Q hQ)]
  (σ : HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne Q.zeroLeviSubgroup))
  {a : ℂ} (ha₂ : a ^ 2 = 1)
  (hcompat : ∀ h : P.wallLeviSign hh ht Q hQ ∈ Subgroup.connectedComponentOfOne Q.zeroLeviSubgroup,
    ∀ x, σ.action ⟨P.wallLeviSign hh ht Q hQ,h⟩ x = a • x)

local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "U" => P.wallLeviExtension hh ht Q hQ
local notation "hC" => P.wallLeviSign_mem_center hh ht Q hQ
local notation "hC₂" => P.wallLeviSign_sq hh ht Q hQ
local notation "ho" => Q.zeroLevi.isOpen_connectedComponentOfOne
private local instance : (H ⊔ Subgroup.zpowers (P.wallLeviSign hh ht Q hQ) : Subgroup M).Normal :=
  P.wallLeviExtension_normal hh ht Q hQ
private local instance : Fintype (M ⧸ (H ⊔ Subgroup.zpowers (P.wallLeviSign hh ht Q hQ) : Subgroup M)) := qF

/-- Representation on the norm-one Levi induced from the connected series
extended by the prescribed scalar on the coroot sign. -/
def wallLeviRepresentation : HilbertRepresentation.{v,w} M :=
  centralInvolutionInduction H σ hC hC₂ ha₂ hcompat ho

local notation "δ" => P.wallLeviRepresentation hh ht Q hQ σ ha₂ hcompat

set_option maxHeartbeats 1600000 in
theorem wallLeviRepresentation_model :
    ∃ (π : U →* (σ.Space →L[ℂ] σ.Space)),
      (∀ x : H, π (Subgroup.inclusion (P.connectedComponent_le_wallLeviExtension hh ht Q hQ) x) =
        σ.action x) ∧ (∀ v, π (P.wallLeviExtensionSign hh ht Q hQ) v = a • v) ∧
      ∃ e : (δ).Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : M ⧸ U => σ.Space),
        ∀ (m : M) v, e ((δ).action m v) = finiteIndexInducedAction U π m (e v) := by
  exact ⟨centralInvolutionAction H σ hC hC₂ ha₂ hcompat,
    centralInvolutionAction_inclusion H σ hC hC₂ ha₂ hcompat,
    centralInvolutionAction_sign H σ hC hC₂ ha₂ hcompat (P.wallLeviExtensionSign hh ht Q hQ).property,
    centralInvolutionInductionEquiv H σ hC hC₂ ha₂ hcompat ho,
    centralInvolutionInductionEquiv_intertwines H σ hC hC₂ ha₂ hcompat ho⟩

set_option maxHeartbeats 1600000 in
theorem isBasicData_wallLeviRepresentation [MeasurableSpace G] [BorelSpace G]
    (μ : Measure Q.zeroLevi.zeroGroup) [μ.IsHaarMeasure]
    (hi : σ.IsIrreducible) (hd : IsDiscreteSeries Q.zeroLevi.identityComponent σ
      (Q.zeroLevi.componentSliceMeasure Q.zeroLevi_zeroGroup_eq_top μ))
    (hsep : ∀ g ∉ U, ∀ T : σ.Space →L[ℂ] σ.Space,
      (∀ (h : H) x, T (σ.action h x) = σ.action (MulAut.conjNormal g h) (T x)) → T = 0) :
    Q.IsBasicData δ 0 ∧ Q.zeroLevi.IsIrreducibleDiscreteSeries δ := by
  have hs := Q.zeroLevi.lieSplitComponent_eq_bot_of_isCompactCartan
    (Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ)
  have hδ : Q.zeroLevi.IsIrreducibleDiscreteSeries δ :=
    Q.zeroLevi.isIrreducibleDiscreteSeries_centralInvolutionInduction Q.zeroLevi_zeroGroup_eq_top
      hs μ σ hC hC₂ ha₂ hcompat hi hd hsep
  exact ⟨⟨⟨(h ⊓ R.realKAlgebra).comap Q.zeroLeviLieAlgebra.incl,
    isCartanSubalgebra_zeroLevi_compactPart hh Q hQ, fun _ hX => hX.2⟩, Or.inl hδ⟩, hδ⟩

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
