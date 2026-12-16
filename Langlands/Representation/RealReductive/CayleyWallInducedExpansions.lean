import Langlands.Representation.RealReductive.CayleyLeviExponentialGerms
import Langlands.Representation.RealReductive.InducedCartanExpansions
import Langlands.Representation.RealReductive.CartanDimension

/-! # The ambient infinitesimal character of a Cayley wall induction -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical ContDiff Manifold Topology
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {h : LieSubalgebra ℝ R.lieAlgebra}

namespace ParabolicPair
variable (Q : ParabolicPair R) (hh : R.IsThetaStableCartan h)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
local notation "B" => Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra h
local notation "ι" => Q.zeroLeviCartanInclusion RealReductive.zeroLeviLieAlgebra hh hQ

include hh hQ in
private theorem exists_attachedCartanSplitting :
    ∃ e : (Q.splitPart × B) ≃ₗ[ℝ] h, Q.IsCartanLeviSplitting e := by
  have hB := Q.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra hh hQ
  obtain ⟨L,e,hL,he⟩ := Q.exists_cartan_sum RealReductive.zeroLeviLieAlgebra B
    (RealReductiveGroup.IsCompactCartan.isThetaStableCartan Q.zeroLevi hB)
  have hle : L ≤ h := by
    intro X hX
    obtain ⟨⟨a,t⟩,hat⟩ := e.surjective ⟨X,hX⟩
    obtain ⟨Y,hY,hYa⟩ := Submodule.mem_map.mp (hQ ▸ a.property :
      (a : 𝔸) ∈ (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    have hEq : X = Y + (ι t : R.lieAlgebra) := by
      rw [← show (e (a,t) : R.lieAlgebra) = X from congrArg Subtype.val hat]
      exact Subtype.ext ((he a t).trans (congrArg₂ (· + ·) hYa.symm
        (Q.coe_zeroLeviLieInclusion RealReductive.zeroLeviLieAlgebra t).symm))
    rw [hEq]
    exact h.add_mem hY.1 (ι t).property
  have hEq : L = h := LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le
    (show L.toSubmodule ≤ h.toSubmodule from hle)
    (le_of_eq ((R.finrank_cartan_eq_rank hh.1).trans (R.finrank_cartan_eq_rank hL).symm)))
  subst L
  exact ⟨e,he⟩

/-- The Cartan splitting over the compact zero Levi Cartan for a parabolic
attached to the entire noncompact part of the Cartan. -/
def attachedCartanSplitting : (Q.splitPart × B) ≃ₗ[ℝ] h :=
  (Q.exists_attachedCartanSplitting hh hQ).choose

theorem isCartanLeviSplitting_attached : Q.IsCartanLeviSplitting (Q.attachedCartanSplitting hh hQ) :=
  (Q.exists_attachedCartanSplitting hh hQ).choose_spec

end ParabolicPair

namespace RealReductiveGroup.RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "ι" => Q.zeroLeviCartanInclusion zeroLeviLieAlgebra hh hQ
local notation "hB" => Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
local notation "M" => Q.zeroLeviSubgroup
local notation "U" => P.wallLeviExtension hh ht Q hQ

set_option maxHeartbeats 800000 in
/-- When the compact parameter kills the normal, its transported parameter
is the extension of the wall form by zero on the split direction. -/
theorem inducesCartanCharacter_wallLevi {lam : k →ₗ[ℝ] ℂ} {Δ : Set (k →ₗ[ℝ] ℂ)}
    (hΔ : R.IsPositiveSystem k Δ) (hz : lam (P.inverseCayleyNormal hh.1) = 0) :
    Q.InducesCartanCharacter 0 (P.wallLeviParameterCharacter hh Q hQ lam)
      (R.compactCartanCentralCharacter ht hΔ lam) := by
  have he := Q.isCartanLeviSplitting_attached hh hQ
  have hl : Q.zeroLevi.RepresentsCartanCharacter (And.left hB) (P.wallLeviParameterCharacter hh Q hQ lam)
      (P.wallLeviForm hh Q hQ lam) := rfl
  have hL : R.RepresentsCartanCharacter hh.1 (R.compactCartanCentralCharacter ht hΔ lam)
      (P.splitWallParameter hh lam) := P.splitWallParameter_character hh ht lam hΔ
  apply he.inducesCartanCharacter hl hL
  intro a t
  have ha : (a : 𝔸) ∈ Submodule.span ℝ ({((P.coroot : R.lieAlgebra) : 𝔸)} : Set 𝔸) :=
    (P.splitPart_eq_corootSpan_of_compact hh ht Q hQ).le a.property
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp ha
  have hx : Q.attachedCartanSplitting hh hQ (a,t) = r • P.coroot + ι t :=
    Subtype.ext (Subtype.ext ((he a t).trans (congrArg₂ (· + ·) hr.symm
      (Q.coe_zeroLeviLieInclusion zeroLeviLieAlgebra t).symm)))
  rw [hx, map_add, map_smul, P.splitWallParameter_coroot, hz, mul_zero, smul_zero, zero_add,
    show (0 : Q.ComplexDual) a = 0 from rfl, add_zero]
  rfl

variable [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {μM : Measure Q.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}

set_option maxHeartbeats 1200000 in
theorem hasPolynomialCartanExpansions_of_wallLeviSeries [Fintype (M ⧸ U)]
    {S : Finset (k →ₗ[ℝ] ℂ)} {β lam : k →ₗ[ℝ] ℂ} {δ : HilbertRepresentation.{v,w} M}
    {Δ : Set (k →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem k Δ)
    (hz : lam (P.inverseCayleyNormal hh.1) = 0) (hR : R.IsConnectedRealPoints)
    (hw : P.IsWallLeviSeries hh ht Q hQ μM S β lam δ)
    (hd : Q.IsBasicData δ 0) (hirr : Q.zeroLevi.IsIrreducibleDiscreteSeries δ)
    (hΘ : IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ 0) 1 μ Θ) :
    R.HasPolynomialCartanExpansions (Θ ∘ (R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan ht)).symm)
      (R.compactCartanCentralCharacter ht hΔ lam) := by
  have hI := Q.zeroLevi_isInnerType (Q.leviGroup_isInnerType adjointTorusCentralizerStatement
    R.isInnerType_of_connectedSpace)
  obtain ⟨Θδ,hδ⟩ := exists_regularCharacter_of_discreteSeries_fullSlice hI
    Q.zeroLevi_zeroGroup_eq_top μM hirr
  exact Q.hasPolynomialCartanExpansions_of_induction_zero hR (R.zeroGroup_eq_top_of_isCompactCartan ht)
    hd hδ (P.inducesCartanCharacter_wallLevi hh ht Q hQ hΔ hz)
    (P.hasCartanExponentialGerms_of_wallLeviSeries hh ht Q hQ hw hδ) hΘ

end RealReductiveGroup.RealCartanRootTriple
end Langlands.RealReductive
