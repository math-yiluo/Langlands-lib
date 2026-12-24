import Langlands.Representation.RealReductive.CayleyConnectedWall
import Langlands.Representation.RealReductive.CayleyVectorDescent

/-! # Doubling a sum of limits along a compact centralizer -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal RealCartanRootTriple.wallLeviExtension_normal
open private strict_chamber_of_singular_pair from
  Langlands.Representation.RealReductive.CayleyWallConstituent
universe u v w k
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 2500000

/-- A power-of-two limit sum with a compact Cartan of the inducing zero Levi
through the trace-dual vector of its common parameter. -/
def ParabolicPair.HasLimitSumThrough (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (t : LieSubalgebra ℝ R.lieAlgebra) (lam : t →ₗ[ℝ] ℂ) (n : ℕ) : Prop :=
  R.HasLimitSumAt.{u,v,k,max v w} t lam (P.normalizedInduction σ ν) (2 ^ n) ∧
    P.zeroLevi.HasCompactCartanThrough ((R.corootVector t lam : R.lieAlgebra) : A)

namespace RealReductiveGroup.RealCartanRootTriple
section Terminal
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ} {δ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup}
  [MeasurableSpace G] {μ : Measure Q.zeroLevi.zeroGroup}
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "U" => C.wallLeviExtension hh ht Q hQ
local notation "c" => C.wallLeviSign hh ht Q hQ
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "L" => C.wallLeviForm hh Q hQ
local notation "S₀" => strictParameterRoots ht lam
include hα ht
variable [ConnectedSpace G]

private theorem terminal_at_parameter
    (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ)
    (hl : Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ δ B (L lam))
    (hz : R.rootPairing T lam β = 0) (hp : R.IsSingularOnlyAt lam β)
    (hs : ∀ x, δ.action c x = wallResidualSign S₀ β lam • x) :
    Q.HasLimitSumThrough.{u,v,w,k} δ 0 T lam 1 := by
  let : Nontrivial δ.Space := hd.1.1
  obtain ⟨x,hx⟩ := exists_ne (0 : δ.Space)
  have hi := C.isHarishChandraParameter_of_wallResidualSign hh hα ht Q hQ hz hp hd hl ⟨x,hx,hs x⟩
  have hb : R.IsRoot T β := (C.inverseCayleyRoot_isNoncompact hh).1.1.1
  have hw := hp.isCompactRegularWall ht hi hb (C.not_isCompactRoot_inverseCayleyRoot hh) hz
  have hz' : R.rootPairing T lam (-β) = 0 := by
    rw [R.rootPairing_eq_im_apply_corootVector T ht.1] at hz ⊢
    simp [hz]
  have ha := (strict_chamber_of_singular_pair ht (compactCartanRootNegation R T ht β hb).2
    hp.neg hz').2.1
  let : Finite (M ⧸ U) := C.wallLeviExtension_finite hh ht Q hQ
  let f : Fintype (M ⧸ U) := Fintype.ofFinite (M ⧸ U)
  refine ⟨?_, _, Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ,
    _, C.wallLeviForm_vector hh hα ht Q hQ hw⟩
  rw [pow_one]
  refine (hasWallDoubling.{u,v,w,k,w,k} R C hh ht Q hQ hα hw).1
    (C.isWallLeviLimit_of_wallLeviSeries hh hα ht Q hQ (μ := μ) hw ?_)
  obtain ⟨σ,hσ,j,hj⟩ := hl
  have hu : Q.IsBasicData δ 0 := ⟨Q.isCuspidal_of_hasCompactCartan
    ⟨_,Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ⟩,.inl hd⟩
  refine ⟨σ,hσ,?_⟩
  let : (H ⊔ Subgroup.zpowers c : Subgroup M).Normal := C.wallLeviExtension_normal hh ht Q hQ
  let : Fintype (M ⧸ (H ⊔ Subgroup.zpowers c : Subgroup M)) := f
  exact HilbertRepresentation.exists_centralInvolutionModel_of_embedding H σ
    (C.wallLeviSign_mem_center hh ht Q hQ) (C.wallLeviSign_sq hh ht Q hQ) δ hd.1 hu.isUnitary
    hσ.2.2.2.2.1 j hj (fun y => hs (j y))
    (C.wallLeviConnectedSeries_intertwiner_eq_zero hh hα ht Q hQ hw.1
      (C.corootGenerator_inverseCayleyRoot hh ht) ha hi hσ)
    (C.wallLeviExtensionSign hh ht Q hQ).property
end Terminal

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
variable (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "L" => C.wallLeviConnectedParameter hh Q hQ
local notation "t'" => Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra h
local notation "t₀" => Q.zeroLevi.identityComponentCartanSubalgebra t'
local notation "U" => C.wallLeviExtension hh ht Q hQ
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
private theorem wall_of_inner_sum (hα : R.IsRealCartanRoot h α)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hn : lam N = 0)
    (hr : R.IsRegularOnCompactRoots lam)
    {c : P.zeroLeviSubgroup} (hc : (c : G) = C.corootSign)
    (he : ∃ z : σ.Space, z ≠ 0 ∧ σ.action c z = C.corootParitySign • z)
    (hτ : (B).IsComponentConstituent σ₀ τ) {n : ℕ}
    (hs : (B).componentPair.HasLimitSumThrough.{u,v,w,k} τ ν₀ t₀ (L lam) n) :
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
      y _ (Filter.Eventually.of_forall fun _ => hscalar _)
  obtain ⟨j,hj⟩ := hτ.exists_induction_embedding ν₀ hI hu
  let : Nontrivial τ.Space := hτ.1.1
  let : Nontrivial (ρ₀).Space := (B).componentPair.nontrivial_normalizedInduction τ ν₀
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  exact C.integral_of_parity_and_centralAction hh ht Q hQ hα hp hn (δ := δ₀) (ρ := ρ₀) hsign
    hs.1.hasCartanCentralAction j hj

private theorem cartan_of_inner_sum (hα : R.IsRealCartanRoot h α)
    (hw : R.IsCompactRegularWall S β lam) {n : ℕ}
    (hs : (B).componentPair.HasLimitSumThrough.{u,v,w,k} τ ν₀ t₀ (L lam) n) :
    (B).HasComponentCartanBound U := by
  have hv := (B).hasCompactCartanThrough_of_componentPair hs.2
  rw [C.wallLeviConnectedParameter_vector hh hα ht Q hQ hw] at hv
  obtain ⟨t,ht',X,hX⟩ := hv
  refine ⟨t,ht',fun g => C.mem_wallLeviExtension_of_commute hh ht Q hQ hα hw _ ?_ ?_⟩
  · have hk := (B).zeroLevi.cartanSubgroup_mem_maximalCompact_of_isCompactCartan ht' g
    rw [ParabolicPair.zeroLevi_maximalCompact] at hk
    change ((g : (B).zeroLeviSubgroup) : Q.zeroLeviSubgroup) ∈ Q.zeroLevi.maximalCompact at hk
    rw [Q.zeroLevi_maximalCompact] at hk
    exact hk
  · rw [← hX]
    exact ((B).zeroLevi.adjoint_eq_self_iff_commute _ _).mp (g.property X X.property)

include ht in
/-- Double a sum on the connected Levi using compact regularity and the parity eigenvector. -/
theorem sumThrough_of_normal_zero
    (hα : R.IsRealCartanRoot h α) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ (Submodule.inclusion hle Q.regularElement))
    (hz : ∀ X, ν (Submodule.inclusion hle X) = 0)
    (hn : lam N = 0) (hr : R.IsRegularOnCompactRoots lam)
    {c : P.zeroLeviSubgroup} (hc : (c : G) = C.corootSign)
    (he : ∃ z : σ.Space, z ≠ 0 ∧ σ.action c z = C.corootParitySign • z)
    (hτ : (B).IsComponentConstituent σ₀ τ) {n : ℕ}
    (hs : (B).componentPair.HasLimitSumThrough.{u,v,w,k} τ ν₀ t₀ (L lam) n) :
    P.HasLimitSumThrough.{u,v,w,k} σ ν T lam (n + 1) := by
  obtain ⟨S,hw⟩ := C.wall_of_inner_sum hh ht Q hQ P hle σ ν τ hα hd hn hr hc he hτ hs
  have hv := hs.2
  rw [C.wallLeviConnectedParameter_vector hh hα ht Q hQ hw] at hv
  refine ⟨?_, Q.hasCompactCartanThrough_of_zeroLeviParabolic P hle
    ((B).hasCompactCartanThrough_of_componentPair hv)⟩
  rw [pow_succ']
  refine (hasWallDoubling.{u,v,w,k,w,k} R C hh ht Q hQ hα hw).2 P hle σ ν τ
    (unitary_of_zeroLevi_discreteSeries P σ hd) hν hclosed hz
    (C.componentExtension_of_innerWallTest hh ht Q hQ P hle σ τ hd hw ⟨?_,?_⟩ hτ) hs.1
  · have hI := Q.zeroLevi_isInnerType (Q.leviGroup_isInnerType adjointTorusCentralizerStatement
      R.isInnerType_of_connectedSpace)
    exact ((B).hasComponentStabilizerBound_iff σ₀ U hI
      (Q.zeroLeviParabolicCoefficient_discreteSeries P hle σ hd)).mpr
        (C.cartan_of_inner_sum hh ht Q hQ P hle ν τ hα hw hs)
  · have eq : Q.zeroLeviParabolicCoefficientEquiv P hle
        ((B).compactLeviToZeroLevi m) = c := Subtype.ext hc.symm
    rw [eq]
    exact he
end RealReductiveGroup.RealCartanRootTriple

namespace ParabolicPair.RankOneCayleyChart
open private central_action_of_eigenvector from
  Langlands.Representation.RealReductive.CayleyWallConstituent
variable {Q : ParabolicPair R} (D : Q.RankOneCayleyChart)
local notation "T" => D.C.inverseCayleyCartan (And.left D.hh)
local notation "B" => Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra D.h
local notation "hB" => Q.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra D.hh D.hQ
local notation "K" => Q.zeroLevi.identityComponent
local notation "t₀" => Q.zeroLevi.identityComponentCartanSubalgebra B
local notation "E" => Q.zeroLevi.identityComponentCartanFormEquiv B
local notation "J" => D.C.wallParameterLift D.hh D.hα D.ht Q D.hQ
local notation "β" => D.C.inverseCayleyRoot (And.left D.hh)
local notation "c₀" => D.C.wallLeviSign D.hh D.ht Q D.hQ

variable [ConnectedSpace G] {x : A}

/-- Start the sum from a connected discrete series parameter on the zero Levi. -/
theorem terminal_sumThrough
    (σ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup)
    (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries σ)
    [MeasurableSpace G] {μ : Measure Q.zeroLevi.zeroGroup} {p : B →ₗ[ℝ] ℂ}
    (hp : Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ σ B p)
    (hc : R.HasAbelianCompactCentralizer ((Q.zeroLevi.corootVector B p : Q.zeroLevi.lieAlgebra) : A))
    (he : ∃ z : σ.Space, z ≠ 0 ∧ σ.action c₀ z = D.C.corootParitySign • z) :
    Q.HasLimitSumThrough.{u,v,w,k} σ 0 T (J p) 1 := by
  rw [← D.wallParameterLift_vector] at hc
  have hr := (isRegularOnCompactRoots_iff_abelianCompactCentralizer D.ht).mpr hc
  have hz := D.C.rootPairing_wallParameterLift D.hh D.hα D.ht Q D.hQ p
  have hsing : R.IsSingularOnlyAt (J p) β := by
    intro γ hg hs
    by_cases heq : β = γ
    · exact Or.inl heq.symm
    by_cases hn : β + γ = 0
    · exact Or.inr (eq_neg_of_add_eq_zero_left (by rwa [add_comm] : γ + β = 0))
    have horth := hr.orthogonal D.ht (D.C.inverseCayleyRoot_isNoncompact D.hh).1.1.1 hg hz hs heq hn
    exfalso
    refine D.C.wallParameterLift_regular_on_orthogonal D.hh D.hα D.ht Q D.hQ μ hp γ hg ?_ hs
    rw [← D.C.corootGenerator_inverseCayleyRoot D.hh D.ht, compactCartanCorootGenerator,
      map_smul, horth, smul_zero]
  have hu : Q.IsBasicData σ 0 := ⟨Q.isCuspidal_of_hasCompactCartan ⟨_,hB⟩,.inl hd⟩
  refine D.C.terminal_at_parameter D.hh D.hα D.ht Q D.hQ (μ := μ) hd ?_ hz hsing ?_
  · rwa [D.C.wallLeviForm_wallParameterLift]
  · rw [(D.C.coroot_parity_of_single_pair D.hh D.ht R.isInnerType_of_connectedSpace
      (D.C.wallParameterLift_normal D.hh D.hα D.ht Q D.hQ p) hsing).2]
    exact central_action_of_eigenvector σ hd.1 hu.isUnitary
      (D.C.wallLeviSign_mem_center D.hh D.ht Q D.hQ) he

variable (P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
local notation "U" => Q.zeroLeviParabolic P hle
local notation "σ₀" => Q.zeroLeviParabolicCoefficient P hle

/-- Extend an inner sum retaining its prescribed ambient vector. -/
theorem extend_sumThrough
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ (Submodule.inclusion hle Q.regularElement))
    (he : ∃ z : σ.Space, z ≠ 0 ∧ σ.action (D.inducingSign P hle) z = D.C.corootParitySign • z)
    (τ : HilbertRepresentation.{v,w} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup)
    (hτ : (U).IsComponentConstituent (σ₀ σ) τ)
    (hc : R.HasAbelianCompactCentralizer x) (hx : ∃ X : B, ((X : Q.zeroLevi.lieAlgebra) : A) = x)
    {s : LieSubalgebra ℝ Q.zeroLevi.identityComponent.lieAlgebra} {lam : s →ₗ[ℝ] ℂ} {n : ℕ}
    (hs : (U).componentPair.HasLimitSumThrough.{u,v,w,k} τ 0 s lam n)
    (hl : (((K).corootVector s lam : (K).lieAlgebra) : A) = x) :
    ∃ p : T →ₗ[ℝ] ℂ, P.HasLimitSumThrough.{u,v,w,k} σ 0 T p (n + 1) ∧
      ((R.corootVector T p : R.lieAlgebra) : A) = x := by
  obtain ⟨X,hX⟩ := hx
  have hK := hc.zeroLeviIdentityComponent Q
  have ht := hs.1.1
  have eq : s = t₀ := hK.cartan_eq ht (Q.zeroLevi.isCompactCartan_identityComponentCartanSubalgebra hB)
    _ hl (Q.zeroLevi.identityComponentCartanEquiv B X) hX
  subst s
  obtain ⟨p,rfl⟩ := (E).surjective lam
  rw [Q.zeroLevi.corootVector_identityComponentCartanFormEquiv B (And.left hB)] at hl
  have hv : ((R.corootVector T (J p) : R.lieAlgebra) : A) = x := (D.wallParameterLift_vector p).trans hl
  refine ⟨J p,?_,hv⟩
  have hr : R.IsRegularOnCompactRoots (J p) :=
    (isRegularOnCompactRoots_iff_abelianCompactCentralizer D.ht).mpr (hv.symm ▸ hc)
  apply D.C.sumThrough_of_normal_zero D.hh D.ht Q D.hQ P hle σ 0 τ D.hα hd
    (fun _ => rfl) hclosed (fun _ => rfl) (D.C.wallParameterLift_normal D.hh D.hα D.ht Q D.hQ p)
    hr (c := D.inducingSign P hle) rfl he hτ
  rw [RealCartanRootTriple.wallLeviConnectedParameter,D.C.wallLeviForm_wallParameterLift]
  exact hs
end ParabolicPair.RankOneCayleyChart
end Langlands.RealReductive
