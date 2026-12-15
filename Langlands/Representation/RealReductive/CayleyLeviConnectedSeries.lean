import Langlands.Representation.RealReductive.CayleyLeviRepresentation
import Langlands.Representation.RealReductive.CartanIdentityComponentRoots
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationProof
import Langlands.Representation.RealReductive.FullSliceDiscreteSeriesParametrization
import Langlands.Representation.RealReductive.DiscreteSeriesParameterCentreAction
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreProof
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.CompactCartanSingularSimpleRoot

/-! # The connected discrete series of the Cayley Levi and its central sign -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.LinearLieGroup
open scoped Classical
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private theorem positiveRootsOfForm_dominant_regular {t : LieSubalgebra ℝ R.lieAlgebra}
    {lam : t →ₗ[ℝ] ℂ} {Δ : Set (t →ₗ[ℝ] ℂ)} (ht : R.IsCompactCartan t)
    (hΔ : R.IsPositiveSystem t Δ) (hd : R.IsDominant t Δ lam) (hr : R.IsRegularParameter t lam) :
    R.positiveRootsOfForm t lam = Δ := by
  ext α
  constructor
  · intro hα
    rcases R.mem_or_neg_mem_of_isPositiveSystem ht hΔ hα.1 with h | h
    · exact h
    · have hn := hd (-α) h
      have he : R.rootPairing t lam (-α) = -R.rootPairing t lam α := by
        simp only [R.rootPairing_eq_im_apply_corootVector t ht.1, LinearMap.neg_apply, Complex.neg_im]
      rw [he] at hn
      exact (not_le_of_gt hα.2 (neg_nonneg.mp hn)).elim
  · intro hα
    have h := IsPositiveSystem.isRoot R t hΔ hα
    exact ⟨h, lt_of_le_of_ne (hd α hα) (hr α h).symm⟩

namespace RealCartanRootTriple
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "L" => P.wallLeviForm hh Q hQ
local notation "H" => Subgroup.connectedComponentOfOne Q.zeroLeviSubgroup
local notation "D" => Q.zeroLevi.identityComponent
local notation "t₁" => Q.zeroLevi.identityComponentCartanSubalgebra B
local notation "F" => Q.zeroLevi.identityComponentCartanFormEquiv B
local notation "hB" => Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
local notation "h₁" => Q.zeroLevi.isCompactCartan_identityComponentCartanSubalgebra hB
local notation "C" => P.wallLeviSign hh ht Q hQ

/-- The parameter on the connected norm-one Levi obtained by the inverse Cayley chart. -/
def wallLeviConnectedParameter (lam : k →ₗ[ℝ] ℂ) : t₁ →ₗ[ℝ] ℂ := F (L lam)

variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (ha : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert β S : Finset _) : Set _))
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
  (hI : R.IsInnerType) (hs : β ∉ S) (hn : -β ∉ S)
  (ha' : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert (-β) S : Finset _) : Set _))
  {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (hl : R.IsHarishChandraParameter (P.inverseCayleyCartan hh.1) lam)
  (hd : R.IsDominant (P.inverseCayleyCartan hh.1) ((insert β S : Finset _) : Set _) lam)
local notation "V" => P.wallLeviPositiveRoots hh Q hQ S β
local notation "λ₁" => P.wallLeviConnectedParameter hh Q hQ lam

include hα ht ha hg hI hs hn ha' hl hd in
set_option maxHeartbeats 1500000 in
theorem isHarishChandraParameter_wallLeviConnectedParameter :
    (D).IsHarishChandraParameter t₁ λ₁ := by
  obtain ⟨Δ,hΔ,hd',hi⟩ := P.isHarishChandraParameter_wallLeviForm hh hα ht Q hQ ha hg hI hs hn ha' hl hd
  refine ⟨_, Q.zeroLevi.isPositiveSystem_identityComponentCartanFormEquiv hΔ,
    Q.zeroLevi.isDominant_identityComponentCartanFormEquiv hB.1 hd', ?_⟩
  have hfin := (CuspidalWeyl.finite_system hB hΔ)
  obtain ⟨A,_,rfl⟩ := hfin
  rw [Q.zeroLevi.rho_identityComponentCartanFormEquiv A.finite_toSet,
    wallLeviConnectedParameter, ← map_sub]
  exact Q.zeroLevi.isAnalyticallyIntegral_identityComponentCartanSubalgebra hi

include hα ht ha hg hI hs hn ha' hl hd in
set_option maxHeartbeats 1600000 in
theorem exists_wallLeviConnectedSeries
    (hr : ∀ γ : k →ₗ[ℝ] ℂ, R.IsRoot k γ → γ (P.inverseCayleyNormal hh.1) = 0 →
      R.rootPairing k lam γ ≠ 0) (μ : Measure (D).zeroGroup) [μ.IsHaarMeasure] :
    ∃ σ : HilbertRepresentation.{v,w} H, (D).IsDiscreteSeriesOfParameter t₁ λ₁ μ σ := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have h₀ := Q.zeroLevi.component_zeroGroup_top_of_lieSplitComponent_eq_bot
    (Q.zeroLevi.lieSplitComponent_eq_bot_of_isCompactCartan hB)
  have hreg := (P.isRegularParameter_wallLeviForm_iff hh hα ht Q hQ (lam := lam)).mpr hr
  exact (D).fullSliceRegularParameterExistence_of_discreteSeriesParametrization
    (D).isInnerType_of_connectedSpace (discreteSeriesParametrization D) inferInstance h₀ μ
    inferInstance t₁ λ₁ h₁
    (P.isHarishChandraParameter_wallLeviConnectedParameter hh hα ht Q hQ ha hg hI hs hn ha' hl hd)
    ((Q.zeroLevi.isRegularParameter_identityComponentCartanFormEquiv_iff hB.1 _).mpr hreg)

include hα ht ha hg hd in
set_option maxHeartbeats 1200000 in
theorem positiveRootsOfForm_wallLeviConnectedParameter
    (hr : (D).IsRegularParameter t₁ λ₁) :
    (D).positiveRootsOfForm t₁ λ₁ = F '' (V : Set (B →ₗ[ℝ] ℂ)) :=
  positiveRootsOfForm_dominant_regular h₁
    (Q.zeroLevi.isPositiveSystem_identityComponentCartanFormEquiv
      (P.wallLeviPositiveRoots_isPositiveSystem hh hα ht Q hQ ha hg))
    (Q.zeroLevi.isDominant_identityComponentCartanFormEquiv hB.1
      (P.isDominant_wallLeviForm hh hα ht Q hQ ha hg hd)) hr

include hα ht ha hg hI hs hn ha' hl hd in
set_option maxHeartbeats 2400000 in
theorem wallLeviConnectedSeries_sign {μ : Measure (D).zeroGroup}
    {σ : HilbertRepresentation.{v,w} H} (hσ : (D).IsDiscreteSeriesOfParameter t₁ λ₁ μ σ)
    (hc : C ∈ H) (x : σ.Space) :
    σ.action ⟨C,hc⟩ x = wallResidualSign S β lam • x := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have h₀ := Q.zeroLevi.component_zeroGroup_top_of_lieSplitComponent_eq_bot
    (Q.zeroLevi.lieSplitComponent_eq_bot_of_isCompactCartan hB)
  have hz := (D).center_le_compactCartanSubgroup t₁
  obtain ⟨ξ,_,hξ,hact⟩ := discreteSeriesParameterCentreAction D h₀
    (D).isInnerType_of_connectedSpace (compactCartanExponential D) hz hσ
  rw [P.positiveRootsOfForm_wallLeviConnectedParameter hh hα ht Q hQ ha hg hd hσ.2.2.1,
    Q.zeroLevi.rho_identityComponentCartanFormEquiv (V).finite_toSet,
    wallLeviConnectedParameter, ← map_sub,
    ← P.wallLeviForm_residualWeight hh hα ht Q hQ ha hg hI hs hn ha'] at hξ
  let z : Subgroup.center H := ⟨⟨C,hc⟩, Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext (Subgroup.mem_center_iff.mp (P.wallLeviSign_mem_center hh ht Q hQ) y.val)⟩
  let b : (D).compactCartanSubgroup t₁ := ⟨z,hz z.property⟩
  have hact' : σ.action ⟨C,hc⟩ x = (ξ b : ℂ) • x := hact z x
  rw [hact']
  obtain ⟨Y,hY⟩ := compactCartanExponential D t₁ h₁ b
  rw [hξ Y b hY.symm, Q.zeroLevi.identityComponentCartanFormEquiv_apply,
    P.wallLeviForm_apply hh hα ht]
  let X := (Q.zeroLevi.identityComponentCartanEquiv B).symm Y
  let J := P.wallLeviTangent hh hα ht Q hQ
  have hX : Q.zeroLevi.lieEquivToIdentityComponent (X : Q.zeroLevi.lieAlgebra) =
      (Y : (D).lieAlgebra) := congrArg Subtype.val
        ((Q.zeroLevi.identityComponentCartanEquiv B).apply_symm_apply Y)
  have he : R.exp (J X : R.lieAlgebra) = P.corootSign := by
    rw [P.exp_wallLeviTangent, ← Q.zeroLevi.coe_exp_lieEquivToIdentityComponent, hX, hY]
    rfl
  obtain ⟨χ,_,hχ⟩ := isAnalyticallyIntegral_wallResidualWeight ht ha hl
  let u := Real.pi • R.compactCartanCorootGenerator β
  let t : R.compactCartanSubgroup k := ⟨R.exp (u : R.lieAlgebra),
    R.cartanSlice_mem_compactCartanSubgroup k ht.1 u⟩
  have hu : (t : G) = R.exp (J X : R.lieAlgebra) := by
    rw [he, P.corootSign_eq_exp]
    change R.exp ((Real.pi • R.compactCartanCorootGenerator β : k) : R.lieAlgebra) = _
    rw [hg]
    rfl
  exact congrArg (fun a : ℂ => a • x) ((hχ (J X) t hu).symm.trans (hχ u t rfl))

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
