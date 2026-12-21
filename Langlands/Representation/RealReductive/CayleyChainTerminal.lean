import Langlands.Representation.RealReductive.CayleySignedChain
import Langlands.Representation.RealReductive.CayleyRankOneCriterion
import Langlands.Representation.RealReductive.DiscreteSeriesZeroTranslation

/-! # The last step of a signed chain from the initial Levi parameter -/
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
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 2500000

namespace RealReductiveGroup

theorem IsSingularOnlyAt.isCompactRegularWall [ConnectedSpace G]
    {t : LieSubalgebra ℝ R.lieAlgebra} {lam β : t →ₗ[ℝ] ℂ}
    (hp : R.IsSingularOnlyAt lam β) (ht : R.IsCompactCartan t)
    (hl : R.IsHarishChandraParameter t lam) (hb : R.IsRoot t β)
    (hn : ¬R.IsCompactRoot t β) (hz : R.rootPairing t lam β = 0) :
    R.IsCompactRegularWall (strictParameterRoots ht lam) β lam := by
  obtain ⟨hs,hΔ,hd⟩ := strict_chamber_of_singular_pair ht hb hp hz
  have hr : R.IsRegularOnCompactRoots lam := by
    intro γ hc hzero
    rcases hp γ hc.1 hzero with rfl | rfl
    · exact hn hc
    · exact hn ((R.isCompactRoot_neg_iff ht β).mp hc)
  refine ⟨hΔ,hr.simple ht hΔ hd ⟨Finset.mem_insert_self _ _,hz⟩,hs,hd,hz,?_,hr⟩
  obtain ⟨Γ,hΓ,_,hi⟩ := hl
  obtain ⟨P,hP,rfl⟩ := CuspidalWeyl.finite_system ht hΓ
  obtain ⟨Q,hQ,he⟩ := CuspidalWeyl.finite_system ht hΔ
  rw [← he]
  exact CuspidalWeyl.change_integral ht hP hQ hi

namespace RealCartanRootTriple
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
local notation "D" => Q.zeroLevi.identityComponent
local notation "L" => C.wallLeviForm hh Q hQ
local notation "J" => C.wallParameterLift hh hα ht Q hQ
local notation "S₀" => strictParameterRoots ht lam
include hα ht

/-- Zero translation on the connected Levi preserves the prescribed sign and model. -/
theorem isWallLeviLimit_of_wallLeviSeries [Fintype (M ⧸ U)] {S : Finset (T →ₗ[ℝ] ℂ)}
    (hw : R.IsCompactRegularWall S β lam) (hs : C.IsWallLeviSeries hh ht Q hQ μ S β lam δ) :
    C.IsWallLeviLimit hh ht Q hQ S lam δ := by
  obtain ⟨σ,hσ,hm⟩ := hs
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hu : σ.IsUnitary := fun g => hσ.2.2.2.2.2.1.1
    ⟨g, ((D).zeroGroup_eq_top_of_isCompactCartan hσ.1).ge trivial⟩
  have hg := C.corootGenerator_inverseCayleyRoot hh ht
  have hB := Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
  refine ⟨σ,hσ.2.2.2.2.1,hu,hσ.isLimitOfDiscreteSeries ?_ ?_,hm⟩
  · exact Q.zeroLevi.isPositiveSystem_identityComponentCartanFormEquiv
      (C.wallLeviPositiveRoots_isPositiveSystem hh hα ht Q hQ hw.1 hg)
  · exact Q.zeroLevi.isDominant_identityComponentCartanFormEquiv hB.1
      (C.isDominant_wallLeviForm hh hα ht Q hQ hw.1 hg hw.2.2.2.1)

variable [ConnectedSpace G]

/-- Keep the given inverse Cartan and parameter in the last chain step. -/
theorem hasSignedCayleyChain_of_connectedParameter (hR : R.IsConnectedRealPoints)
    (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ)
    (hl : Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ δ B (L lam))
    (hz : R.rootPairing T lam β = 0) (hp : R.IsSingularOnlyAt lam β)
    (hs : ∀ x, δ.action c x = wallResidualSign S₀ β lam • x) :
    Q.HasSignedCayleyChain δ 0 T lam 1 := by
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
  let f := Fintype.ofFinite (M ⧸ U)
  refine .single hR C hh hα ht Q hQ δ S₀ lam hw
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

/-- The tests on the inducing group give a chain at the specified parameter lift. -/
theorem hasSignedCayleyChain_of_negativeCorootRoots (hR : R.IsConnectedRealPoints)
    (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) {p : B →ₗ[ℝ] ℂ}
    (hl : Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ δ B p)
    (hp : C.IsRegularOnNegativeCorootRoots hh Q hQ p)
    (hs : ∀ x, δ.action c x = C.corootParitySign • x) :
    Q.HasSignedCayleyChain δ 0 T (J p) 1 := by
  have hr := Q.zeroLevi.isRegularParameter_of_connectedDiscreteSeriesParameter
    Q.zeroLevi_zeroGroup_eq_top μ (Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ) hl
  have hp' := (C.isSingularOnlyAt_wallParameterLift_iff hh hα ht Q hQ
    R.isInnerType_of_connectedSpace hr).mpr hp
  refine C.hasSignedCayleyChain_of_connectedParameter hh hα ht Q hQ (μ := μ) hR hd ?_
    (C.rootPairing_wallParameterLift hh hα ht Q hQ p) hp' ?_
  · rwa [C.wallLeviForm_wallParameterLift]
  · rw [(C.coroot_parity_of_single_pair hh ht R.isInnerType_of_connectedSpace
      (C.wallParameterLift_normal hh hα ht Q hQ p) hp').2]
    exact hs
end RealCartanRootTriple
end RealReductiveGroup

namespace ParabolicPair.RankOneCayleyChart
variable {Q : ParabolicPair R} (D : Q.RankOneCayleyChart)
  {δ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup} {η : Q.ComplexDual}

/-- The rank-one test with a specified lift of the connected parameter. -/
def IsReducingAt (δ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup) (η : Q.ComplexDual)
    (lam : D.C.inverseCayleyCartan D.hh.1 →ₗ[ℝ] ℂ) : Prop :=
  let B := Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra D.h
  η (D.C.corootInSplitPart Q D.hQ) = 0 ∧
  (∀ x, δ.action (D.C.wallLeviSign D.hh D.ht Q D.hQ) x = D.C.corootParitySign • x) ∧
  ∃ (_ : MeasurableSpace G) (_ : BorelSpace G) (μ : Measure Q.zeroLevi.zeroGroup)
    (_ : μ.IsHaarMeasure) (p : B →ₗ[ℝ] ℂ),
    Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ δ B p ∧
    D.C.IsRegularOnNegativeCorootRoots D.hh Q D.hQ p ∧
    D.C.wallParameterLift D.hh D.hα D.ht Q D.hQ p = lam

theorem isReducing_iff_exists_isReducingAt :
    D.IsReducing δ η ↔ ∃ lam, D.IsReducingAt δ η lam := by
  constructor
  · rintro ⟨hz,hs,m,b,μ,hμ,p,hl,hp⟩
    exact ⟨_,hz,hs,m,b,μ,hμ,p,hl,hp,rfl⟩
  · rintro ⟨_,hz,hs,m,b,μ,hμ,p,hl,hp,_⟩
    exact ⟨hz,hs,m,b,μ,hμ,p,hl,hp⟩

variable [ConnectedSpace G]

theorem IsReducingAt.hasSignedCayleyChain {lam : D.C.inverseCayleyCartan D.hh.1 →ₗ[ℝ] ℂ}
    (h : D.IsReducingAt δ η lam)
    (hR : R.IsConnectedRealPoints) (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) :
    Q.HasSignedCayleyChain δ η (D.C.inverseCayleyCartan D.hh.1) lam 1 := by
  obtain ⟨hz,hs,m,b,μ,hμ,p,hl,hp,rfl⟩ := h
  rw [(D.eq_zero_iff_coroot η).mpr hz]
  exact D.C.hasSignedCayleyChain_of_negativeCorootRoots D.hh D.hα D.ht Q D.hQ hR hd hl hp hs

/-- The rank-one test supplies the terminal chain on its own inverse Cartan. -/
theorem IsReducing.hasSignedCayleyChain (h : D.IsReducing δ η)
    (hR : R.IsConnectedRealPoints) (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) :
    ∃ lam, Q.HasSignedCayleyChain δ η (D.C.inverseCayleyCartan D.hh.1) lam 1 := by
  obtain ⟨lam,hlam⟩ := D.isReducing_iff_exists_isReducingAt.mp h
  exact ⟨lam,hlam.hasSignedCayleyChain D hR hd⟩

end ParabolicPair.RankOneCayleyChart
end Langlands.RealReductive
