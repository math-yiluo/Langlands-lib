import Langlands.Stabilization.Local.WeightedPadic.ReturnProjections
import Langlands.Stabilization.Local.WeightedPadic.StandardReturnProof
import Langlands.Stabilization.Local.WeightedPadic.ChamberWallProof

/-! # Simultaneous splitting of standard returns by irreducible tests -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal.RegularWeight StandardChart.Return
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r

namespace RationalChambers

open private test_ext from Langlands.Stabilization.Local.WeightedPadic.ReturnKernels
open private block_scalar from Langlands.Stabilization.Local.WeightedPadic.StandardReturnProof
open private base_arrows from Langlands.Stabilization.Local.WeightedPadic.GenericWall

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : Weighted.HeightImage M.α ≃+ Λ}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {C : RationalChambers L e R a} {τ : TemperedOmega.{u} M}
  {N : OpenSubgroup (rationalPoints X.G)} {D : C.Block τ} {S : Set (RealTorus Λ)}

private theorem separating (h : C.HasStandardPairs τ N D S) (x : D.H) (hx : x ≠ 0) :
    ∃ l : D.H →ₗ[ℂ] ℂ, l x ≠ 0 ∧ ∀ P : ↥(parabolics R a), ∀ s ∈ S, ∃ c : ℂ, ∀ y,
      l (product a (D.J s) (D.opp s) P.val 0 y) = c * l y := by
  by_contra hn
  apply hx
  apply test_ext D.inj
  intro A hi ha hu T
  rw [map_zero]
  by_contra ht
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℂ ht
  apply hn
  refine ⟨l.comp (test T D.incl),hl,fun P s hs => ?_⟩
  have : FiniteDimensional ℂ (D.K P.val) := (h.2.2.2.2.2.1 P).1
  obtain ⟨j,hj,hj'⟩ := base_arrows h P
  have hL : CommonLevi C.baseChart (C.chart P) :=
    ⟨(C.inclusions C.A.base).trans (C.inclusions P).symm,
     (C.origins C.A.base).trans (C.origins P).symm,
     (C.A.sameCompact C.A.base).trans (C.A.sameCompact P).symm⟩
  obtain ⟨c,hc⟩ := block_scalar hL h.1 hj hj' s hs A hi ha hu T
  refine ⟨c,fun y => ?_⟩
  simp only [LinearMap.comp_apply,product,hc,map_smul,smul_eq_mul]

private theorem mixed_commute (hl : FullLattice Λ) (h : C.HasStandardPairs τ N D S)
    (P Q : ↥(parabolics R a)) (s t w : RealTorus Λ) (hs : s ∈ S) (ht : t ∈ S) (hw : w ∈ S) :
    Commute (product a (D.J w) (D.opp w) Q.val 0) ((D.opp s P.val 0).comp (D.J t P.val 0)) := by
  have : FiniteDimensional ℂ (D.K P.val) := (h.2.2.2.2.2.1 P).1
  have : FiniteDimensional ℂ (D.K Q.val) := (h.2.2.2.2.2.1 Q).1
  obtain ⟨j,hj,hj'⟩ := base_arrows h Q
  obtain ⟨k,hk,hk'⟩ := base_arrows h P
  obtain ⟨Z,hZ⟩ := standardReturn C τ hl N h.1 S C.A.base Q P D.incl j k _ _ _ _ hj hj' hk hk' w hw
  have h₁ := (hZ t ht).1
  have h₂ := (hZ s hs).2
  unfold Commute SemiconjBy product
  change ((D.opp w Q.val 0).comp (D.J w Q.val 0)).comp ((D.opp s P.val 0).comp (D.J t P.val 0)) =
    ((D.opp s P.val 0).comp (D.J t P.val 0)).comp ((D.opp w Q.val 0).comp (D.J w Q.val 0))
  rw [← ContinuousLinearMap.comp_assoc _ (D.opp s P.val 0),← h₂,
    ContinuousLinearMap.comp_assoc,← h₁,ContinuousLinearMap.comp_assoc]

private theorem continuous_scalar {Y : Type*} [TopologicalSpace Y] {U : Set Y}
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    {T : H →L[ℂ] H} (hn : T ≠ 0) (M : Y → H →L[ℂ] H)
    (hm : ∀ s ∈ U, IsUnit (M s) ∧ ContinuousAt M s)
    (hT : ∀ s ∈ U, ∃ c : ℂ, M s * T = c • T) :
    ∃ b : Y → ℂ, ContinuousOn b U ∧ ∀ s ∈ U, b s ≠ 0 ∧ M s * T = b s • T := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  refine ⟨fun s => l (M s * T),fun s hs => ?_,fun s hs => ?_⟩
  · have hc : ContinuousAt (fun s => M s * T) s := (hm s hs).2.mul continuousAt_const
    exact (l.continuous_of_finiteDimensional.continuousAt.comp hc).continuousWithinAt
  obtain ⟨c,hc⟩ := hT s hs
  have hne : c ≠ 0 := by
    intro h0
    apply hn
    apply (hm s hs).1.mul_right_inj.mp
    rw [hc,h0,zero_smul,mul_zero]
  dsimp only
  rw [hc,map_smul,hl,smul_eq_mul,mul_one]
  exact ⟨hne,rfl⟩

end RationalChambers

open private RationalChambers.regular_pair from Langlands.Stabilization.Local.WeightedPadic.ChamberWallProof

set_option maxHeartbeats 650000 in
/-- Split all the returns at once using scalarity after irreducible tests. -/
theorem returnSplitting : ReturnSplittingStatement.{u,v,r} := by
  intro F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C τ hl N D S h
  let A := fun i : ↥(parabolics R a) × ↥S => product a (D.J i.2.val) (D.opp i.2.val) i.1.val 0
  obtain ⟨n,T,hsum,hT⟩ := ReturnProjections.resolve A (fun x hx => by
    obtain ⟨l,hn,hv⟩ := RationalChambers.separating h x hx
    exact ⟨l,hn,fun i => hv i.1 i.2.val i.2.prop⟩)
  refine ⟨n,T,hsum,fun i => ?_⟩
  obtain ⟨hn,hi,hj,hw,he⟩ := hT i
  refine ⟨hn,hi,hj,fun P hP => ⟨fun s hs t ht => hw _ (fun j => ?_),?_⟩⟩
  · exact RationalChambers.mixed_commute hl h ⟨P,hP⟩ j.1 s t j.2.val hs ht j.2.prop
  · refine RationalChambers.continuous_scalar hn (fun s => product a (D.J s) (D.opp s) P 0)
      (fun s hs => ?_) (fun s hs => he (⟨P,hP⟩,⟨s,hs⟩))
    obtain ⟨_,hu,_,hc⟩ := RationalChambers.regular_pair h hs ⟨P,hP⟩
    exact ⟨hu,hc⟩

end Langlands.Stabilization.Local.WeightedPadic
