import Langlands.Representation.RealReductive.CayleyLeviStabilizer
import Langlands.Representation.RealReductive.CartanIdentityComponentFormulaParameter
import Langlands.Representation.RealReductive.BasicTemperedRegularCharacterSum
import Langlands.Representation.RealReductive.Bridge.ZeroLeviInnerType
import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.LeviInnerType
import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof

/-! # Discrete series on the full Cayley Levi -/
noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Filter
open scoped Classical ContDiff Manifold Topology
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal

universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private theorem localDensity_of_fullSlice (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {π : HilbertRepresentation.{v,w} G} {χ : R.splitComponent →* ℂˣ} {μ : Measure R.zeroGroup}
    {θ : R.zeroGroup → ℂ} (hθ : IsRegularCharacterFunction (R := R) π χ μ θ) :
    IsLocalRegularTraceDensity (R := R) π 1 μ (θ ∘ (R.fullSliceEquiv h₀).symm) := by
  let e := R.fullSliceEquiv h₀
  refine ⟨hθ.1.comp e.symm.continuous.continuousOn (fun _ h => h), fun x hx => ?_⟩
  refine ⟨⟨R.regularSet, R.isOpen_regularSet⟩,hx,Set.Subset.rfl,fun f _ => ?_⟩
  have hf : f.val ∈ TestFunction R χ := (R.mem_testFunction_of_fullSlice h₀ hs).mpr
    ((R.mem_testFunction_of_fullSlice h₀ hs).mp f.property)
  exact ⟨hθ.2.1 f.val hf, hθ.2.2 f.val hf⟩

private theorem transport_component_formula
    {t t' : LieSubalgebra ℝ R.lieAlgebra} (ht : t = t') {I : Type u}
    (r : I → (t →ₗ[ℝ] ℂ)) (s : I → (t' →ₗ[ℝ] ℂ))
    (hr : ∀ α (x : t) (y : t'), (x : R.lieAlgebra) = y → r α x = s α y)
    {lam : I} {V : Set I} {θ : R.zeroGroup → ℂ}
    (hf : R.IsCompactCartanCharacterFormula t (r lam) (r '' V) θ) :
    R.IsCompactCartanCharacterFormula t' (s lam) (s '' V) θ := by
  subst t'
  have he : r = s := funext fun α => LinearMap.ext fun X => hr α X X rfl
  exact he ▸ hf

set_option maxHeartbeats 1200000 in
theorem exists_regularCharacter_of_discreteSeries_fullSlice (hI : R.IsInnerType)
    (h₀ : R.zeroGroup = ⊤) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    {π : HilbertRepresentation.{v,w} G} (hπ : R.IsIrreducibleDiscreteSeries π) :
    ∃ θ : R.zeroGroup → ℂ, IsRegularCharacterFunction (R := R) π 1 μ θ := by
  have hu : IsUnitaryOnZeroGroup R π := by
    obtain ⟨_,_,_,_,hd⟩ := hπ.2.2
    exact hd.1
  refine exists_regularCharacter_of_isUnitaryOnZeroGroup harishChandraRegularCharacter hI
    hπ.1 hu continuous_const ?_ μ
  intro a x
  rw [R.splitComponent_coe_eq_one h₀ hI a, map_one]
  simp

namespace RealCartanRootTriple
attribute [local instance] wallLeviExtension_normal
variable {h : LieSubalgebra ℝ R.lieAlgebra}
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (ha : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert β S : Finset _) : Set _))
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
local notation "V" => P.wallLeviPositiveRoots hh Q hQ S β
local notation "L" => P.wallLeviForm hh Q hQ
local notation "Z" => rankOneRootKernel α
local notation "C" => P.wallLeviSign hh ht Q hQ
variable {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "U" => P.wallLeviExtension hh ht Q hQ
local notation "F" => connectedCartanForm B
local notation "D" => Q.zeroLevi.identityComponent
local notation "hB" => Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
local notation "hU" => P.connectedComponent_le_wallLeviExtension hh ht Q hQ
local notation "t₁" => Q.zeroLevi.identityComponentCartanSubalgebra B
local notation "λ₁" => P.wallLeviConnectedParameter hh Q hQ lam
local notation "E" => Q.zeroLevi.identityComponentCartanFormEquiv B
local notation "c" => P.wallLeviExtensionSign hh ht Q hQ

include ha hg ht hα in
set_option maxHeartbeats 1800000 in
theorem wallLeviConnectedSeries_formula
    (hd : R.IsDominant k Δ₁ lam) {μ : Measure (D).zeroGroup} {σ : HilbertRepresentation.{v,w} H}
    (hσ : (D).IsDiscreteSeriesOfParameter t₁ λ₁ μ σ) :
    ∃ θ : H → ℂ, IsLocalRegularTraceDensity (R := D) σ 1 μ θ ∧
      (D).IsCompactCartanCharacterFormula (Q.zeroLevi.identityComponentCartan B)
        (F (L lam)) (F '' (V : Set _)) (fun z => θ z.val) := by
  have h₀ := Q.zeroLevi.component_zeroGroup_top_of_lieSplitComponent_eq_bot
    (Q.zeroLevi.lieSplitComponent_eq_bot_of_isCompactCartan hB)
  have hs := (D).lieSplitComponent_eq_bot_of_isCompactCartan hσ.1
  obtain ⟨χ,θ,hθ,hform⟩ := hσ.2.2.2.2.2.2
  refine ⟨_,localDensity_of_fullSlice h₀ hs hθ,?_⟩
  change (D).IsCompactCartanCharacterFormula t₁ λ₁ ((D).positiveRootsOfForm t₁ λ₁) θ at hform
  rw [P.positiveRootsOfForm_wallLeviConnectedParameter hh hα ht Q hQ ha hg hd hσ.2.2.1] at hform
  apply transport_component_formula
    (Q.zeroLevi.identityComponentCartan_eq_identityComponentCartanSubalgebra B).symm E F _ hform
  intro γ X Y he
  apply congrArg γ
  exact Subtype.ext (Subtype.ext (congrArg (fun Y₀ : (D).lieAlgebra => (Y₀ : 𝔸)) he))

variable [MeasurableSpace G] [BorelSpace G]
local notation "ν(" μ ")" => Q.zeroLevi.componentSliceMeasure Q.zeroLevi_zeroGroup_eq_top μ

/-- The prescribed connected series extended by the coroot sign and induced
from the enlarged component, up to isometric equivalence. -/
def IsWallLeviSeries [Fintype (M ⧸ U)] (μ : Measure Q.zeroLevi.zeroGroup)
    (S : Finset (k →ₗ[ℝ] ℂ)) (β lam : k →ₗ[ℝ] ℂ) (δ : HilbertRepresentation.{v,w} M) : Prop :=
  ∃ σ : HilbertRepresentation.{v,w} H, (D).IsDiscreteSeriesOfParameter t₁
      (P.wallLeviConnectedParameter hh Q hQ lam) ν(μ) σ ∧
    ∃ π : U →* (σ.Space →L[ℂ] σ.Space),
      (∀ x : H, π (Subgroup.inclusion hU x) = σ.action x) ∧
      (∀ v, π c v = wallResidualSign S β lam • v) ∧
      ∃ e : δ.Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : M ⧸ U => σ.Space),
        ∀ (m : M) v, e (δ.action m v) = finiteIndexInducedAction U π m (e v)

variable [ConnectedSpace G]
include ha hg ht hα in
set_option maxHeartbeats 2400000 in
theorem exists_wallLeviSeries [Fintype (M ⧸ U)] (μ : Measure Q.zeroLevi.zeroGroup) [μ.IsHaarMeasure]
    (hs : β ∉ S) (hn : -β ∉ S) (ha' : R.IsPositiveSystem k Δ₂)
    (hl : R.IsHarishChandraParameter k lam) (hd : R.IsDominant k Δ₁ lam)
    (hr : ∀ γ : k →ₗ[ℝ] ℂ, R.IsRoot k γ → γ (P.inverseCayleyNormal hh.1) = 0 →
      R.rootPairing k lam γ ≠ 0) :
    ∃ δ : HilbertRepresentation.{v,w} M, P.IsWallLeviSeries hh ht Q hQ μ S β lam δ ∧
      Q.IsBasicData δ 0 ∧ Q.zeroLevi.IsIrreducibleDiscreteSeries δ := by
  have hI := R.isInnerType_of_connectedSpace
  let : (ν(μ)).IsHaarMeasure := Q.zeroLevi.isHaarMeasure_componentSliceMeasure
    Q.zeroLevi_zeroGroup_eq_top (Q.zeroLevi.lieSplitComponent_eq_bot_of_isCompactCartan hB) μ
  obtain ⟨σ,hσ⟩ := P.exists_wallLeviConnectedSeries.{u,v,w} hh hα ht Q hQ ha hg hI hs hn ha' hl hd hr ν(μ)
  have hcompat := P.wallLeviConnectedSeries_sign hh hα ht Q hQ ha hg hI hs hn ha' hl hd hσ
  have ha₂ := wallResidualSign_sq hI ht ha hl
  refine ⟨P.wallLeviRepresentation hh ht Q hQ σ ha₂ hcompat,
    ⟨σ,hσ,P.wallLeviRepresentation_model hh ht Q hQ σ ha₂ hcompat⟩,?_⟩
  exact P.isBasicData_wallLeviRepresentation hh ht Q hQ σ ha₂ hcompat μ hσ.2.2.2.2.1
    hσ.2.2.2.2.2.1 (P.wallLeviConnectedSeries_intertwiner_eq_zero hh hα ht Q hQ ha hg ha' hl hσ)

variable {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)
local notation "g" => P.wallCartanPoint hh ht b
variable {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup} (hd : Q.IsBasicData δ 0)
  (μM : Measure Q.zeroLevi.zeroGroup) [μM.IsHaarMeasure]
  (hirr : Q.zeroLevi.IsIrreducibleDiscreteSeries δ)
variable
  {χ : R.splitComponent →* ℂˣ}
  (hχ : ∀ (a : R.splitComponent) (v : (Q.normalizedInduction δ 0).Space),
    (Q.normalizedInduction δ 0).action (a : G) v = (↑((χ a)⁻¹) : ℂ) • v)
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
  (hΘ : IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ 0) χ μ Θ)
  (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure]
  [T2Space G] [SecondCountableTopology G]
  {χ₁ χ₂ : R.splitComponent →* ℂˣ} {δ₁ δ₂ : HilbertRepresentation.{v,w} G}
  {Θ₁ Θ₂ : G → ℂ}

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
include hd hirr hχ hΘ μH hg hα hb in
set_option maxHeartbeats 3000000 in
theorem inducedCharacter_eq_adjacent_of_wallLeviSeries [Fintype (M ⧸ U)]
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hΘ₁ : IsLocalRegularTraceDensity δ₁ χ₁ μ Θ₁) (hΘ₂ : IsLocalRegularTraceDensity δ₂ χ₂ μ Θ₂)
    (hseries : P.IsWallLeviSeries hh ht Q hQ μM S β lam δ) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      Θ (g (P.splitWallChart (z,t))) =
        Θ₁ (rankOneRayPoint b P.coroot (z,t)) + Θ₂ (rankOneRayPoint b P.coroot (z,t)) := by
  obtain ⟨σ,hσ,π,hπ,hc,e,he⟩ := hseries
  have hI := Q.zeroLevi_isInnerType (Q.leviGroup_isInnerType adjointTorusCentralizerStatement
    R.isInnerType_of_connectedSpace)
  obtain ⟨Θδ,hδ⟩ := exists_regularCharacter_of_discreteSeries_fullSlice hI
    Q.zeroLevi_zeroGroup_eq_top μM hirr
  obtain ⟨θ,hθ,hform⟩ := P.wallLeviConnectedSeries_formula hh hα ht Q hQ h₁.2.2.1 hg
    h₁.2.2.2.1 hσ
  exact P.inducedCharacter_eq_adjacent_of_induced hh hα ht Q hQ hg hb hd μM hδ hχ μ hΘ μH
    hR hβ hn h₁ h₂ hΘ₁ hΘ₂ σ π hπ hc e he θ hθ hform

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
