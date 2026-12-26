import Langlands.Endoscopy.Weighted.FullMatchingLabels

/-! # The regular sum on rational matching pairs -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 1200000

variable {B₀ : IntegralMatching C M j A r gamma u₀} {D₀ : CommonTwists B₀}

namespace CommonTwists.Full
variable (V : D₀.Full)

/-- The term before averaging, in the normalization with the connected
centralizer quotient in the integral. -/
def summand (q : V.All) : ℂ :=
  (P.sums j).factor (V.label q) * (P.sums j).integral (V.label q)

theorem misses (q : V.All) (hq : ¬ V.survives q) :
    ∀ a, P.R.space.conj a ((P.sums j).δ (V.label q)) ∉ P.R.coset := by
  obtain ⟨g, -, hg⟩ := V.label_spec q
  intro a ha
  apply hq
  apply V.support q (a := g⁻¹ * a)
  rw [← hg, ← P.R.space.conj_mul, mul_inv_cancel_left]
  exact ha

theorem summand_zero (q : V.All) (hq : ¬ V.survives q) : V.summand q = 0 := by
  have hz : (P.sums j).integral (V.label q) = 0 := by
    rw [← (P.comparison unitSpan movingOrder).integral j (V.label q)]
    exact LinearMap.mem_ker.mp (offUnitSpan_le_ker.{a,b,0,e,0} F P.R P.top
      (Submodule.subset_span ⟨_, _, _, P.integrals j (V.label q), V.misses q hq⟩))
  rw [summand, hz, mul_zero]

variable (J : D₀.Refined)

theorem label_restrict (q : Σ _ : D₀.Twists, D₀.Classes) :
    V.label (V.restrictEquiv J (J.pairEquiv q)).val = D₀.family.classes.label q := by
  apply Eq.symm
  apply D₀.family.classes.label_eq
  have h := V.label_spec (V.restrictEquiv J (J.pairEquiv q)).val
  rw [V.point_restrict, J.incl_leviPhi, J.phi_pairEquiv] at h
  exact h

/-- The index in the summand can be taken at the product itself. -/
theorem summand_restrict (p : D₀.Pairs) :
    let q := (V.restrictEquiv J p).val
    V.summand q = (J.componentIndexAt p : ℂ) * P.transferTerm j (V.label q) := by
  obtain ⟨q, rfl⟩ := J.pairEquiv.surjective p
  dsimp only [summand, InducedRegular.transferTerm]
  rw [V.label_restrict, J.componentIndexAt_eq, D₀.family.classes.index_eq]
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ((P.sums j).finiteIndex _))).symm

include J in
theorem average_surviving [Fintype {q : V.All // V.survives q}] :
    (P.sums j).transferred = (Nat.card (DiagramSurvivors Q.point.twist D₀.t) : ℂ)⁻¹ *
      ∑ q : {q : V.All // V.survives q}, V.summand q.val := by
  let _ : Finite D₀.Classes := D₀.family.finite
  let _ := Fintype.ofFinite D₀.Classes
  refine D₀.average.trans ?_
  congr 1
  let f := fun q : Σ _ : D₀.Twists, D₀.Classes =>
    (P.sums j).factor (D₀.family.classes.label q) * (P.sums j).integral (D₀.family.classes.label q)
  refine (Fintype.sum_sigma f).symm.trans ?_
  refine Fintype.sum_equiv (J.pairEquiv.trans (V.restrictEquiv J)) _ _ fun q => ?_
  rw [Equiv.trans_apply, summand, V.label_restrict]

include J in
theorem average_all [Fintype V.All] :
    (P.sums j).transferred = (Nat.card (DiagramSurvivors Q.point.twist D₀.t) : ℂ)⁻¹ *
      ∑ q : V.All, V.summand q := by
  classical
  rw [V.average_surviving J, ← Finset.sum_subtype (Finset.univ.filter V.survives)
    (by simp) V.summand, Finset.sum_filter_of_ne fun q _ => not_imp_comm.mp (V.summand_zero q)]

/-- Formula (2) indexed directly by surviving twists and ordinary Lie classes. -/
theorem average_pairs [Fintype D₀.Pairs] :
    (P.sums j).transferred = (Nat.card (DiagramSurvivors Q.point.twist D₀.t) : ℂ)⁻¹ *
      ∑ p : D₀.Pairs, (J.componentIndexAt p : ℂ) *
        P.transferTerm j (V.label (V.restrictEquiv J p).val) := by
  let _ : Fintype {q : V.All // V.survives q} := Fintype.ofEquiv _ (V.restrictEquiv J)
  rw [V.average_surviving J]
  exact congrArg (_ * ·) (Fintype.sum_equiv (V.restrictEquiv J).symm _ _ fun q => by
    obtain ⟨p, rfl⟩ := (V.restrictEquiv J).surjective q
    rw [Equiv.symm_apply_apply]
    exact V.summand_restrict J p)

end CommonTwists.Full
end Langlands.Endoscopy.Weighted.Unramified
