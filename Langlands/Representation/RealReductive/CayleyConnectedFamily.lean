import Langlands.Representation.RealReductive.CayleyConnectedStep
import Langlands.Representation.RealReductive.CayleyChamberEquivalence
import Langlands.Representation.RealReductive.CayleySeriesSummand
import Langlands.Representation.RealReductive.CayleyFamilyChamber

/-! # Limit sums for full coroot families on connected groups -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w k
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 3500000

namespace CorootFamily
/-- Compatibility of a full family with an inducing pair and a coefficient. -/
def SupportsSeries {m : ℕ} (F : R.CorootFamily m) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) : Prop :=
  P.splitPart = (F.h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype ∧
    F.HasParity P σ ∧ P.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A)

variable [ConnectedSpace G]

private theorem start (F : R.CorootFamily 1)
    (P : ParabolicPair R)
    (hP : P.splitPart = (F.h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hv : F.HasParity P σ)
    (hs : P.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A)) :
    ∃ (t : LieSubalgebra ℝ R.lieAlgebra) (p : t →ₗ[ℝ] ℂ),
      P.HasLimitSumThrough.{u,v,w,k} σ 0 t p 1 ∧
      ((R.corootVector t p : R.lieAlgebra) : A) = ((F.X : R.lieAlgebra) : A) := by
  have ht : R.IsCompactCartan ((F.C 0).inverseCayleyCartan F.hh.1) := by
    apply ((F.C 0).isThetaStableCartan_inverseCayleyCartan F.hh).isCompactCartan_iff_inf_pSpace_eq_bot.mpr
    apply Submodule.finrank_eq_zero.mp
    exact Nat.add_right_cancel (((F.C 0).finrank_inverseCayleyCartan_splitPart F.hh).trans F.hd)
  let E : P.RankOneCayleyChart := ⟨F.h,F.hh,F.α 0,F.hr 0,F.C 0,ht,hP⟩
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace P.zeroLevi.zeroGroup := P.zeroLevi.locallyCompactSpace_zeroGroup
  let μ : Measure P.zeroLevi.zeroGroup := Measure.haar
  let : μ.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure P.zeroLevi.zeroGroup).IsHaarMeasure
  have hc := hasAbelianCompactCentralizer_of_real_roots F.hh F.α F.hr F.ho F.X F.hcov
  obtain ⟨Z,hZ⟩ := P.exists_zeroLeviCartanInclusion_eq RealReductive.zeroLeviLieAlgebra F.hh hP F.X F.hx
  have hz : ((Z : P.zeroLevi.lieAlgebra) : A) = ((F.X : R.lieAlgebra) : A) := by
    rw [← P.coe_zeroLeviLieInclusion RealReductive.zeroLeviLieAlgebra]
    exact congrArg (fun W : F.h => ((W : R.lieAlgebra) : A)) hZ
  obtain ⟨p,hp,he⟩ := hs.exists_connectedParameter (hc.zeroLeviIdentityComponent P)
    (P.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra F.hh hP) Z hz
    P.zeroLevi_zeroGroup_eq_top μ
  refine ⟨_,_,E.terminal_sumThrough σ hd hp (he.symm ▸ hc) ?_,(E.wallParameterLift_vector p).trans he⟩
  obtain ⟨c,hc,hv⟩ := hv 0
  rw [show E.C.wallLeviSign E.hh E.ht P E.hQ = c from Subtype.ext hc.symm]
  exact hv

variable {n : ℕ} (F : R.CorootFamily (n+1)) (P : ParabolicPair R)
  (hP : P.splitPart = (F.h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)

/-- Iterate inside the connected zero Levi at each stage. -/
theorem sumThrough_of_order (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hu : σ.IsUnitary)
    (ho : F.InChamberOrder P hP) (hv : F.HasParity P σ)
    (hs : P.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A)) :
    ∃ (t : LieSubalgebra ℝ R.lieAlgebra) (p : t →ₗ[ℝ] ℂ),
      P.HasLimitSumThrough.{u,v,w,k} σ 0 t p (n+1) ∧
      ((R.corootVector t p : R.lieAlgebra) : A) = ((F.X : R.lieAlgebra) : A) := by
  induction n generalizing G with
  | zero => exact F.start P hP σ hd hv hs
  | succ n ih =>
    obtain ⟨Q,D,⟨hreg,hsp,hsg,hpar,hk⟩,-⟩ :=
      RealCartanRootTriple.exists_corootChart_of_stronglyOrthogonal F.hh F.hd F.α F.C F.hr F.ho
    have hle : Q.splitPart ≤ P.splitPart := by
      rw [hsp]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr ((F.C 0).corootInSplitPart P hP).property
    obtain ⟨τ,hτ,hdτ,huτ,hsτ⟩ := Q.exists_componentConstituent_hasSeriesVector P hle σ hd hu hs
    let : ConnectedSpace (Subgroup.connectedComponentOfOne Q.zeroLeviSubgroup) :=
      isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    have hseries : (Q.zeroLeviParabolic P hle).componentPair.zeroLevi.HasSeriesVector τ
        (((F.tail P hP Q hle hsp).X : Q.zeroLevi.identityComponent.lieAlgebra) : A) := by
      rw [F.tail_X P hP Q hle hsp]
      exact hsτ
    obtain ⟨s,p,hinner,heq⟩ := ih (F.tail P hP Q hle hsp) _ (F.tail_splitPart P hP Q hle hsp)
      τ hdτ huτ (F.tail_inChamberOrder P hP Q hle hsp ho)
      (F.tail_hasParity P σ hP Q hle hsp hd.1 hu hv τ hτ) hseries
    rw [F.tail_X P hP Q hle hsp] at heq
    have hx := hasAbelianCompactCentralizer_of_real_roots F.hh F.α F.hr F.ho F.X F.hcov
    refine ⟨_, D.extend_sumThrough P hle σ hd ?_ ?_ τ hτ hx ?_ hinner heq⟩
    · rw [show Submodule.inclusion hle Q.regularElement = (F.C 0).corootInSplitPart P hP from
        Subtype.ext hreg]
      exact F.head_closed P hP ho
    · obtain ⟨c,he,hc⟩ := hv 0
      rw [show D.inducingSign P hle = c from Subtype.ext (hsg.trans he.symm), hpar]
      exact hc
    · let Y : D.h := ⟨F.X,hk F.X F.hx⟩
      obtain ⟨Z,hZ⟩ := Q.exists_zeroLeviCartanInclusion_eq RealReductive.zeroLeviLieAlgebra D.hh D.hQ Y F.hx
      refine ⟨Z,?_⟩
      rw [← Q.coe_zeroLeviLieInclusion RealReductive.zeroLeviLieAlgebra]
      exact congrArg (fun W : D.h => ((W : R.lieAlgebra) : A)) hZ
end CorootFamily

section ChangeChamber
open InnerOrbital
open private replay substConstants from Langlands.Representation.RealReductive.InnerOrbitalExtension
open private leviOfDense from Langlands.Representation.RealReductive.CayleyConnectedWall
open Lean Meta Elab Tactic

/- Replay the isometric equivalence with the same Levi substitution as for the wall identities. -/
local elab "replay_chamber_equivalence" : tactic => withMainContext do
  let n := ``ParabolicPair.exists_isometryEquiv_withRegular
  let m := ``ParabolicPair.leviGroup_isConnectedRealPoints
  let ls := (← getConstInfo m).levelParams
  let s₀ := (∅ : NameMap (Option (List Name × Expr))).insert ``HullTorusCentralizerStatement none
  let (_, s) ← (replay n).run (s₀.insert m (some (ls, mkConst ``leviOfDense (ls.map Level.param))))
  let result := substConstants s (mkConst n ((← getConstInfo n).levelParams.map Level.param))
  closeMainGoalUsing `replay_chamber_equivalence fun _ _ => pure result

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 9500 in
private theorem dense_chamber_equivalence :
    ∀ {G : Type v} [Group G] [TopologicalSpace G] {A : Type u} [Ring A]
      [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
      [IsTopologicalGroup G] {R : RealReductiveGroup A G}
      (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
      (H : P.splitPart) (hH : P.IsRegularDirection H), DenseInner R → P.IsBasicData σ ν →
      (∀ X, (ν X).re = 0) →
    ∃ e : ((P.withRegular H hH).normalizedInduction σ ν).Space ≃ₗᵢ[ℂ] (P.normalizedInduction σ ν).Space,
      ∀ g x, e (((P.withRegular H hH).normalizedInduction σ ν).action g x) =
        (P.normalizedInduction σ ν).action g (e x) := by
  replay_chamber_equivalence

/-- A chamber change in a connected ambient group preserves the Hilbert representation. -/
theorem _root_.Langlands.RealReductive.ParabolicPair.exists_isometryEquiv_withRegular_of_connected
    [ConnectedSpace G] (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) (H : P.splitPart) (hH : P.IsRegularDirection H)
    (hd : P.IsBasicData σ ν) (hν : ∀ X, (ν X).re = 0) :
    ∃ e : ((P.withRegular H hH).normalizedInduction σ ν).Space ≃ₗᵢ[ℂ] (P.normalizedInduction σ ν).Space,
      ∀ g x, e (((P.withRegular H hH).normalizedInduction σ ν).action g x) =
        (P.normalizedInduction σ ν).action g (e x) := by
  exact dense_chamber_equivalence P σ ν H hH (of_connected R R.isInnerType_of_connectedSpace) hd hν
end ChangeChamber

namespace CorootFamily
variable [ConnectedSpace G] {n : ℕ} (F : R.CorootFamily (n+1)) (P : ParabolicPair R)
  (hP : P.splitPart = (F.h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)

include hP in
/-- Each member doubles the sum. No connectedness assumptions on intermediate centralizers. -/
theorem hasLimitSumAt (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hv : F.HasParity P σ)
    (hs : P.zeroLevi.HasSeriesVector σ ((F.X : R.lieAlgebra) : A)) :
    ∃ (t : LieSubalgebra ℝ R.lieAlgebra) (p : t →ₗ[ℝ] ℂ),
      R.HasLimitSumAt.{u,v,k,max v w} t p (P.normalizedInduction σ 0) (2 ^ (n+1)) ∧
      ((R.corootVector t p : R.lieAlgebra) : A) = ((F.X : R.lieAlgebra) : A) := by
  have hb : P.IsBasicData σ 0 := ⟨P.isCuspidal_of_hasCompactCartan
    ⟨_, P.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra F.hh hP⟩, .inl hd⟩
  obtain ⟨H,hH,ho⟩ := P.exists_orderedRegular (fun i => (F.C i).corootInSplitPart P hP)
  obtain ⟨t,p,⟨⟨ht,hr,_,δ,hδ,hl⟩,_⟩,he⟩ :=
    sumThrough_of_order.{u,v,w,k} F (P.withRegular H hH) hP σ hd hb.isUnitary
      (fun γ hg => ho γ hg.1 hg.2) hv hs
  obtain ⟨e,heq⟩ := P.exists_isometryEquiv_withRegular_of_connected σ 0 H hH hb (fun _ => rfl)
  have hu := P.isUnitary_normalizedInduction σ 0 R.isInnerType_of_connectedSpace hb.isUnitary
    (fun _ => rfl)
  exact ⟨t,p,⟨ht,hr,hu,δ,hδ.of_ambientIsometry e heq,hl⟩,he⟩

theorem hasFineInductionSum (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (h : F.SupportsSeries P σ) :
    P.HasFineInductionSum σ 0 (2 ^ (n+1)) := by
  obtain ⟨_,_,hl,_⟩ := hasLimitSumAt.{u,v,w,w} F P h.1 σ hd h.2.1 h.2.2
  exact hl.hasFineInductionSum
end CorootFamily
end Langlands.RealReductive.RealReductiveGroup
