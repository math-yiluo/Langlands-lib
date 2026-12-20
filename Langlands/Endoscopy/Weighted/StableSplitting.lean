import Langlands.Endoscopy.Weighted.StableFaces
import Langlands.Endoscopy.Weighted.LeviSplitting

/-! # Stable splitting by inversion along the coroot tower -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open CentralProjection

variable {ι : Type*} [Fintype ι] {T : Type*} [CommGroup T]

/-- Distribute a weighted finite sum over a Levi splitting sum. -/
theorem EndoscopicLifts.expand_sum (C : EndoscopicLifts T) [Fintype C.inducedElliptic]
    (d : ι → ι → ℝ) (t : ι → ι → C.inducedElliptic → ℂ) :
    C.expand (fun q => ∑ i, ∑ j, (d i j : ℂ) * t i j q) =
      ∑ i, ∑ j, (d i j : ℂ) * C.expand (t i j) := by
  unfold EndoscopicLifts.expand
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => mul_left_comm _ _ _

variable [PartialOrder ι] [OrderBot ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {I : Type*} [Finite I] {D : CorootSystem I T} {M : Set I}
  {G : LeviSpaces ι E} {Place : Type*}

/-- A family of root subsystems for each ambient Levi, closed under proper
elliptic children, with complementary fixed centres on the contributing cuts. -/
structure StableRows (G : LeviSpaces ι E) (D : CorootSystem I T) (M : Set I) where
  face : ι → LeviFace D M
  admits : ι → Node M → Prop
  closed : ∀ L R, admits L R → ∀ q : D.Proper R, admits L (D.child R q.val.val)
  complementary : ∀ L R, admits L R → ∀ A B, G.d L A B ≠ 0 →
    (face A).Present R → (face B).Present R → (face A).Complementary (face B) R

namespace StableRows
attribute [local instance] CorootSystem.ellipticFintype
variable (X : StableRows G D M)

/-- Ordinary splitting reindexed by the ambient Levi faces, with absent faces zero. -/
def Ordinary (P : PlacePartition Place) (J : Set Place → Node M → ℂ) : Prop :=
  ∀ L R, X.admits L R → J P.whole R = ∑ A, ∑ B,
    (G.d L A B : ℂ) * (X.face A).value (J P.keep) R * (X.face B).value (J P.remove) R

/-- The stable splitting formula at every admitted node. -/
theorem stable (P : PlacePartition Place) (J : Set Place → Node M → ℂ)
    (ho : X.Ordinary P J) (L : ι) (R : Node M) (hr : X.admits L R) :
    let S := fun V => (D.tower (D.finiteLifts M)).stable (J V)
    S P.whole R = ∑ A, ∑ B, (G.d L A B : ℂ) *
      (X.face A).stableTerm (X.face B) (S P.keep) (S P.remove) R := by
  let S := fun V => (D.tower (D.finiteLifts M)).stable (J V)
  let t (A B : ι) := (X.face A).stableTerm (X.face B) (S P.keep) (S P.remove)
  refine D.stable_of_reconstruct (X.admits L) (X.closed L) (J P.whole)
    (fun H => ∑ A, ∑ B, (G.d L A B : ℂ) * t A B H) ?_ R hr
  intro H hh
  rw [ho L H hh]
  refine ((D.lifts H).expand_sum (G.d L) (fun A B q => t A B (D.child H q.val))).trans ?_
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  change (G.d L A B : ℂ) * D.reconstruct (t A B) H = _
  by_cases hd : G.d L A B = 0
  · simp [hd]
  · unfold t S
    rw [LeviFace.reconstruct_term _ _ H (X.complementary L H hh A B hd),
      D.reconstruct_stable, D.reconstruct_stable, mul_assoc]

/-- In the original rows the fixed centres of the faces themselves give the
stable kernel `e` on the Levi poset. -/
theorem splitsOn (P : PlacePartition Place)
    (J : Set Place → Node M → ℂ) (ho : X.Ordinary P J)
    (hr : ∀ L, X.admits L (X.face L).roots)
    (hm : ∀ A L, A ≤ L → (X.face A).roots.val ⊆ (X.face L).roots.val)
    (hz : ∀ A, (X.face A).Z = D.center (X.face A).roots.val) :
    SplitsOn P (G.e (fun A => (X.face A).Z))
      (fun V A => (D.tower (D.finiteLifts M)).stable (J V) (X.face A).roots) := by
  intro L
  rw [X.stable P J ho L _ (hr L)]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  by_cases hd : G.d L A B = 0
  · simp [LeviSpaces.e, hd]
  obtain ⟨ha, hb, -⟩ := (G.d_ne_zero_iff L A B).mp hd
  have hc (U : ι) (h : U ≤ L) : (X.face U).cut (X.face L).roots = (X.face U).roots :=
    Subtype.ext (Set.inter_eq_self_of_subset_right (hm U L h))
  simp only [LeviFace.stableTerm, LeviFace.value, LeviFace.Present, LeviFace.Zcut,
    hc A ha, hc B hb, hz, Subgroup.relIndex_self, ne_eq, one_ne_zero, not_false_eq_true,
    ite_true, LeviSpaces.e, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

end StableRows
end Langlands.Endoscopy.Weighted
