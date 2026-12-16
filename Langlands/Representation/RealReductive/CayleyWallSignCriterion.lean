import Langlands.Representation.RealReductive.CayleyWallParameterLift
import Langlands.Representation.RealReductive.AdjointSpinRhoProof

/-! # The central sign and integrality on a single Cayley wall -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical InnerProductSpace
namespace Langlands.RealReductive
open private isAnalyticallyIntegral_of_periods from
  Langlands.Representation.RealReductive.AdjointSpinRhoProof
open private central_action_of_eigenvector from
  Langlands.Representation.RealReductive.CayleyWallConstituent
namespace RealReductiveGroup
open private strict_chamber_of_singular_pair from
  Langlands.Representation.RealReductive.CayleyWallConstituent
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}

namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
local notation "k" => C.inverseCayleyCartan (And.left hh)
local notation "b" => C.inverseCayleyRoot (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "N" => C.inverseCayleyNormal (And.left hh)
local notation "T" => C.inverseCayleyTangent (And.left hh)
local notation "E" => C.wallLeviCartanEquiv hh hα ht Q hQ
local notation "L" => C.wallLeviForm hh Q hQ
local notation "hB" => Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
open private action_zpow_of_sq from Langlands.Representation.RealReductive.CayleyLeviTrace
local notation "Z" => rankOneRootKernel α
local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "c" => C.wallLeviSign hh ht Q hQ
local notation "m" => C.wallLeviExponential hh hα ht Q hQ
local notation "D" => Q.zeroLevi.identityComponent
local notation "t₁" => Q.zeroLevi.identityComponentCartanSubalgebra B
local notation "F" => Q.zeroLevi.identityComponentCartanFormEquiv B

include ht in
/-- The normal coordinate of a compact period is an integral multiple of π. -/
theorem exists_wallLogarithm_of_period (X : k) (hX : R.exp (X : R.lieAlgebra) = 1) :
    ∃ (z : Z) (n : ℤ), X = T z + n • (Real.pi • N) := by
  have hb : R.IsRoot k b := (C.inverseCayleyRoot_isNoncompact hh).1.1.1
  obtain ⟨χ,_,hχ⟩ := R.isAnalyticallyIntegral_of_isRoot ht hb
  have hx : Complex.exp (b X) = 1 := by
    simpa only [map_one, Units.val_one] using (hχ X 1 hX.symm).symm
  obtain ⟨z,hz,r,he⟩ := (C.mem_inverseCayleyCartan hh.1 X).mp X.property
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp hx
  rw [C.inverseCayleyRoot_apply hh.1 X z r he] at hn
  have hr : r = n * Real.pi := by
    have hi := congrArg Complex.im hn
    simp at hi
    linarith
  refine ⟨⟨z,hz⟩,n,?_⟩
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← hr]
  exact Subtype.ext he

variable {δ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup}

set_option maxHeartbeats 1800000 in
/-- Test periods by the action on the compact normal half-period and the
central exponentials in the tangent directions. -/
theorem isAnalyticallyIntegral_of_wallLeviAction (W : k →ₗ[ℝ] ℂ)
    (ha : ∀ y : δ.Space, δ.action c y = Complex.exp (W (Real.pi • N)) • y)
    (x : δ.Space) (hx : x ≠ 0)
    (hm : ∀ z : Z, m z ∈ Subgroup.center M → δ.action (m z) x = Complex.exp (W (T z)) • x) :
    R.IsAnalyticallyIntegral k W := by
  have hc := C.wallLeviSign_sq hh ht Q hQ
  have hsq : Complex.exp (W (Real.pi • N)) ^ 2 = 1 := by
    apply smul_left_injective ℂ hx
    change Complex.exp (W (Real.pi • N)) ^ 2 • x = (1 : ℂ) • x
    rw [one_smul, sq, ← smul_smul, ← ha, ← ha, ← mul_apply_eq_comp, ← map_mul,
      ← sq, hc, map_one, one_apply_eq_self]
  apply isAnalyticallyIntegral_of_periods R ht W
  intro X hX
  obtain ⟨z,n,rfl⟩ := C.exists_wallLogarithm_of_period hh ht X hX
  have he : m z * c ^ n = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, C.coe_wallLeviExponential, Subgroup.coe_zpow, C.coe_wallLeviSign,
      ← C.exp_wallLogarithm hh, hX, Subgroup.coe_one]
  have hz : m z ∈ Subgroup.center M := by
    rw [eq_inv_of_mul_eq_one_left he]
    exact (Subgroup.center M).inv_mem ((Subgroup.center M).zpow_mem
      (C.wallLeviSign_mem_center hh ht Q hQ) n)
  rw [map_add, map_zsmul, zsmul_eq_mul, Complex.exp_add, Complex.exp_int_mul, mul_comm]
  apply smul_left_injective ℂ hx
  change (Complex.exp (W (Real.pi • N)) ^ n * Complex.exp (W (T z))) • x = (1 : ℂ) • x
  rw [one_smul, ← smul_smul, ← hm z hz, ← map_smul, ← action_zpow_of_sq Q hc hsq ha,
    ← mul_apply_eq_comp, ← map_mul, he, map_one, one_apply_eq_self]

variable {lam : (C.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "S" => strictParameterRoots ht lam
local notation "V" => C.wallLeviPositiveRoots hh Q hQ S b
local notation "W" => wallResidualWeight S b lam
local notation "a" => wallResidualSign S b lam

/-- A nonzero vector realizes the residual sign on the central coroot element. -/
def HasWallResidualSign (lam : k →ₗ[ℝ] ℂ) (δ : HilbertRepresentation.{v,w} M) : Prop :=
  ∃ x : δ.Space, x ≠ 0 ∧ δ.action c x = wallResidualSign (strictParameterRoots ht lam) b lam • x

variable [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure Q.zeroLevi.zeroGroup}
  {σ : HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne Q.zeroLeviSubgroup)}

omit [BorelSpace G] in
set_option maxHeartbeats 2000000 in
/-- On a central tangent exponential the embedded series acts by the residual
weight, even before integrality on the inverse Cartan has been established. -/
theorem wallLeviExponential_action_of_connectedConstituent
    (hz : R.rootPairing k lam b = 0) (hp : R.IsSingularOnlyAt lam b)
    (hσ : (D).IsDiscreteSeriesOfParameter t₁ (C.wallLeviConnectedParameter hh Q hQ lam)
      (Q.zeroLevi.componentSliceMeasure Q.zeroLevi_zeroGroup_eq_top μ) σ)
    (j : σ.Space →ₗᵢ[ℂ] δ.Space) (hj : ∀ (g : H) x, j (σ.action g x) = δ.action g (j x))
    (x : σ.Space) (z : Z) (hz' : m z ∈ Subgroup.center M) :
    δ.action (m z) (j x) = Complex.exp (W (T z)) • j x := by
  have hb : R.IsRoot k b := (C.inverseCayleyRoot_isNoncompact hh).1.1.1
  have hneg : R.rootPairing k lam (-b) = 0 := by
    rw [R.rootPairing_eq_im_apply_corootVector k ht.1] at hz ⊢
    simp [hz]
  obtain ⟨hs,ha,hd⟩ := strict_chamber_of_singular_pair ht hb hp hz
  obtain ⟨hn,ha',_⟩ := strict_chamber_of_singular_pair ht (compactCartanRootNegation R k ht b hb).2 hp.neg hneg
  have hg := C.corootGenerator_inverseCayleyRoot hh ht
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have h₀ := Q.zeroLevi.component_zeroGroup_top_of_lieSplitComponent_eq_bot
    (Q.zeroLevi.lieSplitComponent_eq_bot_of_isCompactCartan hB)
  have hcen := (D).center_le_compactCartanSubgroup t₁
  obtain ⟨ξ,_,hξ,hact⟩ := discreteSeriesParameterCentreAction D h₀
    (D).isInnerType_of_connectedSpace (compactCartanExponential D) hcen hσ
  rw [C.positiveRootsOfForm_wallLeviConnectedParameter hh hα ht Q hQ ha hg hd hσ.2.2.1,
    Q.zeroLevi.rho_identityComponentCartanFormEquiv (V).finite_toSet,
    wallLeviConnectedParameter, ← map_sub,
    ← C.wallLeviForm_residualWeight hh hα ht Q hQ ha hg R.isInnerType_of_connectedSpace hs hn ha'] at hξ
  let Y := Q.zeroLevi.identityComponentCartanEquiv B ((E).symm z)
  let g := (D).exp (Y : (D).lieAlgebra)
  have he : (g : M) = m z := Q.zeroLevi.coe_exp_lieEquivToIdentityComponent _
  let u : Subgroup.center H := ⟨g, Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext (Subgroup.mem_center_iff.mp (show (g : M) ∈ Subgroup.center M by rw [he]; exact hz') y.val)⟩
  let t : (D).compactCartanSubgroup t₁ := ⟨u,hcen u.property⟩
  have hu : σ.action g x = (ξ t : ℂ) • x := hact u x
  rw [hξ Y t rfl, Q.zeroLevi.identityComponentCartanFormEquiv_apply,
    show (Q.zeroLevi.identityComponentCartanEquiv B).symm Y = (E).symm z from
      (Q.zeroLevi.identityComponentCartanEquiv B).symm_apply_apply _,
    C.wallLeviForm_apply_symm hh hα ht] at hu
  rw [← he, ← hj, hu, map_smul]

omit [BorelSpace G] in
include hα in
set_option maxHeartbeats 1800000 in
/-- For a parameter singular only at the Cayley pair, the central sign forces
Harish-Chandra integrality on the compact inverse Cartan. -/
theorem isHarishChandraParameter_of_wallResidualSign
    (hz : R.rootPairing k lam b = 0) (hp : R.IsSingularOnlyAt lam b)
    (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ)
    (hl : Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ δ B (L lam))
    (hs : C.HasWallResidualSign hh ht Q hQ lam δ) : R.IsHarishChandraParameter k lam := by
  have hb : R.IsRoot k b := (C.inverseCayleyRoot_isNoncompact hh).1.1.1
  obtain ⟨_,ha,hdom⟩ := strict_chamber_of_singular_pair ht hb hp hz
  have hbasic : Q.IsBasicData δ 0 := ⟨Q.isCuspidal_of_hasCompactCartan ⟨_,hB⟩,Or.inl hd⟩
  obtain ⟨σ,hσ,j,hj⟩ := hl
  let : Nontrivial σ.Space := hσ.2.2.2.2.1.1
  obtain ⟨x,hx⟩ := exists_ne (0 : σ.Space)
  have hsign (y : δ.Space) : δ.action c y = Complex.exp (W (Real.pi • N)) • y := by
    rw [← C.corootGenerator_inverseCayleyRoot hh ht]
    exact central_action_of_eigenvector δ hd.1 hbasic.isUnitary
      (C.wallLeviSign_mem_center hh ht Q hQ) hs y
  have hw : R.IsAnalyticallyIntegral k (W) :=
    C.isAnalyticallyIntegral_of_wallLeviAction hh hα ht Q hQ W hsign (j x)
      (fun he => hx (j.injective (he.trans (map_zero j).symm)))
      (C.wallLeviExponential_action_of_connectedConstituent hh hα ht Q hQ hz hp hσ j hj x)
  refine ⟨_,ha,hdom,?_⟩
  have hi : (∑ γ ∈ wallPairedRoots S b, γ) ∈ R.analyticallyIntegralForms k := by
    refine (R.analyticallyIntegralForms k).sum_mem ?_
    intro γ hγ
    exact R.isAnalyticallyIntegral_of_isRoot ht (IsPositiveSystem.isRoot R k ha
      (Finset.mem_insert_of_mem (Finset.mem_filter.mp hγ).1))
  have he := (R.analyticallyIntegralForms k).sub_mem hw hi
  rw [wallResidualWeight, add_sub_cancel_right] at he
  exact he

set_option maxHeartbeats 1800000 in
/-- The inducing series is the wall series if the lift has just the Cayley
pair of singular roots and the sign occurs on a nonzero vector. -/
theorem hasOnePairWallSeries_of_wallParameterLift [μ.IsHaarMeasure]
    (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) {p : B →ₗ[ℝ] ℂ}
    (hl : Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ δ B p)
    (hp : R.IsSingularOnlyAt (C.wallParameterLift hh hα ht Q hQ p) b)
    (hs : C.HasWallResidualSign hh ht Q hQ (C.wallParameterLift hh hα ht Q hQ p) δ) :
    Q.HasOnePairWallSeries δ := by
  have hz := C.rootPairing_wallParameterLift hh hα ht Q hQ p
  have h : Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ δ B
      (L (C.wallParameterLift hh hα ht Q hQ p)) := by
    rw [C.wallLeviForm_wallParameterLift]
    exact hl
  have hi := C.isHarishChandraParameter_of_wallResidualSign hh hα ht Q hQ hz hp hd h hs
  obtain ⟨σ,hσ,j,hj⟩ := h
  exact C.hasOnePairWallSeries_of_connectedConstituent hh hα ht Q hQ hi hz hp hd hσ j hj fun _ => hs

set_option maxHeartbeats 1600000 in
/-- The transformed Hilbert decomposition at zero exponent under the
single-pair and sign tests on the lifted Levi parameter. -/
theorem hasCayleyDecomposition_of_wallParameterLift [μ.IsHaarMeasure]
    (hR : R.IsConnectedRealPoints) (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ)
    {p : B →ₗ[ℝ] ℂ}
    (hl : Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ δ B p)
    (hp : R.IsSingularOnlyAt (C.wallParameterLift hh hα ht Q hQ p) b)
    (hs : C.HasWallResidualSign hh ht Q hQ (C.wallParameterLift hh hα ht Q hQ p) δ) :
    Q.HasCayleyDecomposition δ 0 := by
  have hbasic : Q.IsBasicData δ 0 := ⟨Q.isCuspidal_of_hasCompactCartan ⟨_,hB⟩,Or.inl hd⟩
  exact Q.hasCayleyDecomposition_of_wallSeries δ hR hd hbasic.isUnitary
    (C.hasOnePairWallSeries_of_wallParameterLift hh hα ht Q hQ hd hl hp hs)

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
