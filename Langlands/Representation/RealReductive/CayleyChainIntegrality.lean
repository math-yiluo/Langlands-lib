import Langlands.Representation.RealReductive.CayleyChainVector
import Langlands.Representation.RealReductive.LimitCentralExponential
import Langlands.Representation.RealReductive.CompactRootWallChambers
import Langlands.Representation.RealReductive.CayleyWallSignCriterion

/-! # Recovering integrality at a Cayley step from a signed inner chain -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Filter
open scoped Classical Langlands.RealReductive Topology
namespace Langlands.RealReductive
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal RealCartanRootTriple.wallLeviExtension_normal
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 2500000

namespace RealReductiveGroup
variable {t : LieSubalgebra ℝ R.lieAlgebra} {β lam : t →ₗ[ℝ] ℂ}

/-- Two chambers differing only at `β`, with `lam` dominant on the positive side. -/
def IsDominantWallPair (R : RealReductiveGroup A G) {t : LieSubalgebra ℝ R.lieAlgebra}
    (S : Finset (t →ₗ[ℝ] ℂ)) (β lam : t →ₗ[ℝ] ℂ) : Prop :=
  β ∉ S ∧ -β ∉ S ∧ R.IsPositiveSystem t ((insert β S : Finset _) : Set _) ∧
    R.IsPositiveSystem t ((insert (-β) S : Finset _) : Set _) ∧
    R.IsDominant t ((insert β S : Finset _) : Set _) lam

/-- Perturb the dual vector along the chosen wall, keeping all strict signs. -/
theorem exists_isDominantWallPair (ht : R.IsCompactCartan t) (hβ : R.IsRoot t β)
    (hz : R.rootPairing t lam β = 0) : ∃ S, R.IsDominantWallPair S β lam := by
  obtain ⟨Y,hY⟩ := exists_isGenericCompactRootWall ht hβ
  let X := R.corootVector t lam
  have hx : β X = 0 := by
    rw [R.rootPairing_eq_im_apply_corootVector t ht.1] at hz
    exact Complex.ext ((compactCartanRootNegation R t ht β hβ).1 X) hz
  let Z (s : ℝ) := X + s • Y
  have hZ : Continuous Z := by unfold Z; fun_prop
  have h0 : Z 0 = X := by simp [Z]
  have hsign : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ γ, R.IsCartanRoot t γ →
      (γ ≠ β → γ ≠ -β → γ (Z s) ≠ 0) ∧ (0 < (γ (Z s)).im → 0 ≤ (γ X).im) := by
    refine (finite_cartanRoots ht.1).eventually_all.mpr ?_
    intro γ hγ
    have hc : Continuous (fun s => (γ (Z s)).im) :=
      Complex.continuous_im.comp (γ.continuous_of_finiteDimensional.comp hZ)
    rcases lt_trichotomy (γ X).im 0 with hn | he | hp
    · apply Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
        (show (γ (Z 0)).im < 0 by rwa [h0]))] with s hs
      exact ⟨fun _ _ h => hs.ne (by rw [h, Complex.zero_im]), fun h => (hs.not_gt h).elim⟩
    · have hg : γ X = 0 := Complex.ext ((compactCartanRootNegation R t ht γ hγ).1 X) he
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine ⟨fun h₁ h₂ => ?_, fun _ => he.ge⟩
      unfold Z
      rw [map_add, hg, zero_add, map_smul]
      exact smul_ne_zero (ne_of_gt (show 0 < s from hs)) (hY.2 γ hγ h₁ h₂)
    · apply Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds
        (show 0 < (γ (Z 0)).im by rwa [h0]))] with s hs
      exact ⟨fun _ _ h => hs.ne' (by rw [h, Complex.zero_im]), fun _ => hp.le⟩
  obtain ⟨s,hs⟩ := hsign.exists
  have hw : R.IsGenericCompactRootWall β (Z s) :=
    ⟨by simp [Z, hx, hY.1], fun γ hγ => (hs γ hγ).1⟩
  have hn : R.IsGenericCompactRootWall (-β) (Z s) :=
    ⟨by simp [hw.1], fun γ hγ ha hb => hw.2 γ hγ (by simpa using hb) ha⟩
  have hf : (R.positiveRootsOf t (Z s)).Finite := (finite_cartanRoots ht.1).subset fun _ h => h.1
  refine ⟨hf.toFinset, ?_, ?_, ?_, ?_, ?_⟩
  · simp [positiveRootsOf, hw.1]
  · simp [positiveRootsOf, hw.1]
  · rw [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact hw.isPositiveSystem_insert ht hβ
  · rw [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact hn.isPositiveSystem_insert ht (compactCartanRootNegation R t ht β hβ).2
  · rw [Finset.coe_insert, Set.Finite.coe_toFinset]
    rintro γ (rfl | hγ)
    · exact hz.ge
    rw [R.rootPairing_eq_im_apply_corootVector t ht.1]
    exact (hs γ hγ.1).2 hγ.2

end RealReductiveGroup

namespace ParabolicPair
open private normalizedInductionIsometry from
  Langlands.Representation.RealReductive.InductionOrthogonalSum
universe i

/-- Induce the coefficient inclusion on the identity component, then use the
compact model to view it inside the full induction. -/
theorem IsComponentConstituent.exists_induction_embedding {P : ParabolicPair R}
    {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
    {τ : HilbertRepresentation.{v,i} P.componentPair.zeroLeviSubgroup}
    (hτ : P.IsComponentConstituent σ τ) (ν : P.ComplexDual) (hI : R.IsInnerType)
    (hu : σ.IsUnitary) :
    ∃ j : (P.componentPair.normalizedInduction τ ν).Space →ₗᵢ[ℂ] (P.normalizedInduction σ ν).Space,
      ∀ (g : Subgroup.connectedComponentOfOne G) x,
        j ((P.componentPair.normalizedInduction τ ν).action g x) =
          (P.normalizedInduction σ ν).action (g : G) (j x) := by
  obtain ⟨i,hi⟩ := hτ.2
  let e := P.componentInductionEquiv σ ν hI hu
  let J := normalizedInductionIsometry P.componentPair (σ := τ) (τ := P.componentCoefficient σ) ν i hi
  refine ⟨e.symm.toLinearIsometry.comp J, fun g x => ?_⟩
  apply e.injective
  change e (e.symm (J ((P.componentPair.normalizedInduction τ ν).action g x))) = e (P.normalizedInductionRep σ ν g (e.symm (J x)))
  unfold e
  rw [P.componentInductionEquiv_intertwines, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact P.componentPair.normalizedInductionMap_intertwines (σ := τ) (τ := P.componentCoefficient σ)
    ν i.toContinuousLinearMap hi g x
end ParabolicPair

namespace RealReductiveGroup.RealCartanRootTriple
open private rootPairing_self_pos from
  Langlands.Representation.RealReductive.CompactCartanRhoDominance
open private central_action_of_eigenvector from
  Langlands.Representation.RealReductive.CayleyWallConstituent
open private unitary_of_zeroLevi_discreteSeries from
  Langlands.Representation.RealReductive.ComponentInductionSum
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1))
  [ConnectedSpace G] {S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)}
  {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "N" => C.inverseCayleyNormal (And.left hh)
local notation "Δ" => ((insert β S : Finset _) : Set (T →ₗ[ℝ] ℂ))

include ht in
omit [ConnectedSpace G] in
theorem rootPairing_eq_zero_of_normal (hn : lam N = 0) : R.rootPairing T lam β = 0 := by
  have hb : R.IsRoot T β := (C.inverseCayleyRoot_isNoncompact hh).1.1.1
  have he := R.compactCartanCorootEvaluation_eq_im_generator β lam
  rw [C.corootGenerator_inverseCayleyRoot hh ht, hn, Complex.zero_im,
    R.compactCartanCorootEvaluation_apply] at he
  exact (mul_eq_zero.mp he).resolve_left (div_ne_zero two_ne_zero (rootPairing_self_pos R ht hb).ne')

include ht in
/-- The parity computation needs no integrality once both chambers are given. -/
theorem wallResidualSign_of_dominantWallPair (hp : R.IsDominantWallPair S β lam)
    (hn : lam N = 0) : wallResidualSign S β lam = C.corootParitySign := by
  obtain ⟨hb,hnb,ha,ha',_⟩ := hp
  have hI := R.isInnerType_of_connectedSpace
  rw [corootParitySign, C.ncard_negativeCorootRoots hh, ← C.corootGenerator_inverseCayleyRoot hh ht,
    ncard_negative_coroot_roots hI ht hb hnb ha ha', Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  rw [← C.corootGenerator_inverseCayleyRoot hh ht] at hn
  exact wallResidualSign_eq_pow_paired hI ht hb hnb ha ha' hn

variable (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "D" => Q.zeroLevi.identityComponent
local notation "L" => C.wallLeviConnectedParameter hh Q hQ
local notation "t'" => Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra h
local notation "t₀" => Q.zeroLevi.identityComponentCartanSubalgebra t'
local notation "V" => C.wallLeviPositiveRoots hh Q hQ S β
local notation "W" => wallResidualWeight S β lam

/-- Transfer the central action at the restricted parameter back to tangent
directions of the inverse Cartan. -/
theorem wallLeviExponential_action_of_centralAction (hα : R.IsRealCartanRoot h α)
    (hp : R.IsDominantWallPair S β lam) {δ : HilbertRepresentation.{v,w} M}
    {ρ : HilbertRepresentation.{v,w} H} (haction : (D).HasCartanCentralAction t₀ (L lam) ρ)
    (j : ρ.Space →ₗᵢ[ℂ] δ.Space) (hj : ∀ (g : H) x, j (ρ.action g x) = δ.action g (j x))
    (x : ρ.Space) (z : rankOneRootKernel α)
    (hz : C.wallLeviExponential hh hα ht Q hQ z ∈ Subgroup.center M) :
    δ.action (C.wallLeviExponential hh hα ht Q hQ z) (j x) =
      Complex.exp (W (C.inverseCayleyTangent hh.1 z)) • j x := by
  obtain ⟨hs,hn,ha,ha',_⟩ := hp
  have hg := C.corootGenerator_inverseCayleyRoot hh ht
  have hΓ := Q.zeroLevi.isPositiveSystem_identityComponentCartanFormEquiv
    (C.wallLeviPositiveRoots_isPositiveSystem hh hα ht Q hQ ha hg)
  let E := C.wallLeviCartanEquiv hh hα ht Q hQ
  let Y := Q.zeroLevi.identityComponentCartanEquiv t' (E.symm z)
  let g := (D).exp (Y : (D).lieAlgebra)
  have he : (g : M) = C.wallLeviExponential hh hα ht Q hQ z :=
    Q.zeroLevi.coe_exp_lieEquivToIdentityComponent _
  have hcen : g ∈ Subgroup.center H := Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext (Subgroup.mem_center_iff.mp (show (g : M) ∈ Subgroup.center M by rw [he]; exact hz) y.val)
  have hu := haction _ hΓ Y hcen x
  rw [Q.zeroLevi.rho_identityComponentCartanFormEquiv (V).finite_toSet,
    wallLeviConnectedParameter, ← map_sub,
    ← C.wallLeviForm_residualWeight hh hα ht Q hQ ha hg R.isInnerType_of_connectedSpace hs hn ha',
    Q.zeroLevi.identityComponentCartanFormEquiv_apply,
    show (Q.zeroLevi.identityComponentCartanEquiv t').symm Y = E.symm z from
      (Q.zeroLevi.identityComponentCartanEquiv t').symm_apply_apply _,
    C.wallLeviForm_apply_symm hh hα ht] at hu
  rw [← he, ← hj, hu, map_smul]

/-- A connected constituent with the restricted central action suffices to
test integrality, provided the full action has the coroot parity sign. -/
theorem integral_of_parity_and_centralAction (hα : R.IsRealCartanRoot h α)
    (hp : R.IsDominantWallPair S β lam) (hn : lam N = 0)
    {δ : HilbertRepresentation.{v,w} M} {ρ : HilbertRepresentation.{v,w} H}
    (hsign : ∀ y, δ.action (C.wallLeviSign hh ht Q hQ) y = C.corootParitySign • y)
    (haction : (D).HasCartanCentralAction t₀ (L lam) ρ) [Nontrivial ρ.Space]
    (j : ρ.Space →ₗᵢ[ℂ] δ.Space) (hj : ∀ (g : H) x, j (ρ.action g x) = δ.action g (j x)) :
    R.IsAnalyticallyIntegral T (lam - rho Δ) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : ρ.Space)
  have ha (y : δ.Space) : δ.action (C.wallLeviSign hh ht Q hQ) y =
      Complex.exp (W (Real.pi • N)) • y := by
    rw [hsign, ← C.wallResidualSign_of_dominantWallPair hh ht hp hn,
      ← C.corootGenerator_inverseCayleyRoot hh ht]
    rfl
  have hw := C.isAnalyticallyIntegral_of_wallLeviAction hh hα ht Q hQ W ha (j x)
    (fun h => hx (j.injective (h.trans (map_zero j).symm)))
    (C.wallLeviExponential_action_of_centralAction hh ht Q hQ hα hp haction j hj x)
  have hi : (∑ γ ∈ wallPairedRoots S β, γ) ∈ R.analyticallyIntegralForms T := by
    refine (R.analyticallyIntegralForms T).sum_mem ?_
    intro γ hγ
    exact R.isAnalyticallyIntegral_of_isRoot ht (IsPositiveSystem.isRoot R T hp.2.2.1
      (Finset.mem_insert_of_mem (Finset.mem_filter.mp hγ).1))
  have he := (R.analyticallyIntegralForms T).sub_mem hw hi
  rw [wallResidualWeight, add_sub_cancel_right] at he
  exact he

variable (P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (τ : HilbertRepresentation.{v,w} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup)
local notation "B" => Q.zeroLeviParabolic P hle
local notation "σ₀" => Q.zeroLeviParabolicCoefficient P hle σ
local notation "ν₀" => Q.zeroLeviParabolicInnerParameter P hle ν
local notation "m" => C.innerWallSign hh ht Q hQ B
local notation "δ₀" => ParabolicPair.normalizedInduction B σ₀ ν₀
local notation "ρ₀" => ParabolicPair.normalizedInduction (ParabolicPair.componentPair B) τ ν₀

include ht in
/-- At the next Cayley step the sign on the original coefficient and the
central character of the inner sum yield the compact wall hypotheses. -/
theorem exists_compactRegularWall_of_innerChain (hα : R.IsRealCartanRoot h α)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hn : lam N = 0)
    (hr : R.IsRegularOnCompactRoots lam)
    {c : P.zeroLeviSubgroup} (hc : (c : G) = C.corootSign)
    (he : ∃ z : σ.Space, z ≠ 0 ∧ σ.action c z = C.corootParitySign • z)
    (hτ : (B).IsComponentConstituent σ₀ τ) {n : ℕ}
    (hs : (B).componentPair.HasSignedCayleyChain τ ν₀ t₀ (L lam) n) :
    ∃ S, R.IsCompactRegularWall S β lam := by
  have hz := C.rootPairing_eq_zero_of_normal hh ht hn
  obtain ⟨S,hp⟩ := exists_isDominantWallPair ht (C.inverseCayleyRoot_isNoncompact hh).1.1.1 hz
  have ha := hp.2.2.1
  have hdom := hp.2.2.2.2
  refine ⟨S,ha,hr.simple ht ha hdom ⟨Finset.mem_insert_self _ _,hz⟩,hp.1,hdom,hz,?_,hr⟩
  have hI := Q.zeroLevi_isInnerType (Q.leviGroup_isInnerType adjointTorusCentralizerStatement
    R.isInnerType_of_connectedSpace)
  have hd' := Q.zeroLeviParabolicCoefficient_discreteSeries P hle σ hd
  have hu := unitary_of_zeroLevi_discreteSeries B σ₀ hd'
  have hz' : (B).compactLeviToZeroLevi m ∈ Subgroup.center (B).zeroLeviSubgroup := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    exact Subtype.ext (Subgroup.mem_center_iff.mp (C.wallLeviSign_mem_center hh ht Q hQ) g.val)
  have eq : Q.zeroLeviParabolicCoefficientEquiv P hle ((B).compactLeviToZeroLevi m) = c :=
    Subtype.ext hc.symm
  rw [← eq] at he
  have hscalar := central_action_of_eigenvector σ₀ hd'.1 hu hz' (a := C.corootParitySign) he
  have hsign (y : (δ₀).Space) : (δ₀).action (C.wallLeviSign hh ht Q hQ) y = C.corootParitySign • y :=
    (B).action_eq_smul_of_compactModel σ₀ ν₀ hI hu m (C.wallLeviSign_mem_center hh ht Q hQ)
      y _ (Eventually.of_forall fun _ => hscalar _)
  obtain ⟨j,hj⟩ := hτ.exists_induction_embedding ν₀ hI hu
  let : Nontrivial τ.Space := hτ.1.1
  let : Nontrivial (ρ₀).Space := (B).componentPair.nontrivial_normalizedInduction τ ν₀
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hsum := ParabolicPair.HasSignedCayleyChain.hasLimitSumAt.{u,v,w,w} hs
  exact C.integral_of_parity_and_centralAction hh ht Q hQ hα hp hn (δ := δ₀) (ρ := ρ₀) hsign
    hsum.hasCartanCentralAction j hj

include ht in
/-- Extend a signed chain without assuming a chamber, simplicity or analytic
integrality at the new wall. -/
theorem hasSignedCayleyChain_of_normal_zero (hR : R.IsConnectedRealPoints)
    (hα : R.IsRealCartanRoot h α) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ (Submodule.inclusion hle Q.regularElement))
    (hz : ∀ X, ν (Submodule.inclusion hle X) = 0)
    (hn : lam N = 0) (hr : R.IsRegularOnCompactRoots lam)
    {c : P.zeroLeviSubgroup} (hc : (c : G) = C.corootSign)
    (he : ∃ z : σ.Space, z ≠ 0 ∧ σ.action c z = C.corootParitySign • z)
    (hτ : (B).IsComponentConstituent σ₀ τ) {n : ℕ}
    (hs : (B).componentPair.HasSignedCayleyChain τ ν₀ t₀ (L lam) n) :
    P.HasSignedCayleyChain σ ν T lam (n + 1) := by
  obtain ⟨S,hw⟩ := C.exists_compactRegularWall_of_innerChain hh ht Q hQ P hle σ ν τ hα hd hn hr hc he hτ hs
  exact C.hasSignedCayleyChain_of_innerChain hh ht Q hQ P hle σ ν τ hR hα hd hν hclosed hz hw hc he hτ hs

/-- Lift a given inner parameter by zero in the normal direction. The only
root regularity test required is on compact roots of the inverse Cartan. -/
theorem hasSignedCayleyChain_wallParameterLift (hR : R.IsConnectedRealPoints)
    (hα : R.IsRealCartanRoot h α) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ (Submodule.inclusion hle Q.regularElement))
    (hz : ∀ X, ν (Submodule.inclusion hle X) = 0)
    (p : t' →ₗ[ℝ] ℂ) (hr : R.IsRegularOnCompactRoots (C.wallParameterLift hh hα ht Q hQ p))
    {c : P.zeroLeviSubgroup} (hc : (c : G) = C.corootSign)
    (he : ∃ z : σ.Space, z ≠ 0 ∧ σ.action c z = C.corootParitySign • z)
    (hτ : (B).IsComponentConstituent σ₀ τ) {n : ℕ}
    (hs : (B).componentPair.HasSignedCayleyChain τ ν₀ t₀
      (Q.zeroLevi.identityComponentCartanFormEquiv t' p) n) :
    P.HasSignedCayleyChain σ ν T (C.wallParameterLift hh hα ht Q hQ p) (n + 1) := by
  apply C.hasSignedCayleyChain_of_normal_zero hh ht Q hQ P hle σ ν τ hR hα hd hν hclosed hz
    (C.wallParameterLift_normal hh hα ht Q hQ p) hr hc he hτ
  rw [wallLeviConnectedParameter,C.wallLeviForm_wallParameterLift hh hα ht Q hQ]
  exact hs

end RealReductiveGroup.RealCartanRootTriple
end Langlands.RealReductive
