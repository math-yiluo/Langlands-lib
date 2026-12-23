import Langlands.Endoscopy.Weighted.AuxiliaryProduct
import Langlands.Endoscopy.Weighted.UnitBlocks

/-! # Standard auxiliary comparison for blocks with constant heights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection Multiplicative Classical
open scoped ValuativeRel

universe u x y a b c v w
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum.{a,b,c}} {Γ : Type v} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}

namespace InvariantCut
variable (h : InvariantCut σ M) (H : (h.cuts E).Centers (h.spaces e))

theorem admits_base (E : RootInduction ρ σ S M) :
    (h.cuts E).Admits ⊥ ⟨S, Set.Subset.rfl⟩ := by
  apply StableTower.Reachable.initial
  refine ⟨E.elliptic, 1, ?_⟩
  change S = {i | i ∈ M ∧ (E.κ * 1) (ofAdd (D.datum.coroot i)) = 1}
  apply Set.ext
  intro i
  simp only [Set.mem_ofPred_eq, MonoidHom.mul_apply, MonoidHom.one_apply, mul_one]
  exact E.roots i

theorem node_bot (q : (H.coset.parameters ⊥).Lift) : (H.coset.node ⊥ q).val = S := by
  apply Set.Subset.antisymm _ (H.coset.node ⊥ q).property
  intro i hi
  refine (E.roots i).mpr ⟨hi.1, ?_⟩
  have hz : q.property.choose.val (ofAdd (D.datum.coroot i)) = 1 :=
    q.property.choose.property.2 i hi.1
  have ht : (E.κ * q.property.choose.val) (ofAdd (D.datum.coroot i)) = 1 := hi.2
  rwa [MonoidHom.mul_apply, hz, mul_one] at ht

/-- At the bottom there is a unique elliptic lift and its two fixed-centre
indices agree. The stable value is the ordinary value. -/
theorem evaluate_bot (f : Node S → ℂ) :
    H.coset.evaluate f ⊥ = f ⟨S, Set.Subset.rfl⟩ := by
  let K := H.coset.lifts ⊥
  have idx (q : K.toLiftCoset.Lift) :
      centerIndex K.G (K.induced q) = K.leviIndex := by
    change ((originalSystem D σ).center M).relIndex
      ((originalSystem D ρ).center (H.coset.node ⊥ q).val) = K.leviIndex
    rw [h.node_bot H q]
    rfl
  have hn : K.leviIndex ≠ 0 := E.elliptic
  let q₀ := K.base (by rw [idx]; exact hn)
  have uniq (q : K.inducedElliptic) : q = q₀ := by
    apply Subtype.ext
    apply Subtype.ext
    change q.val.val = QuotientGroup.mk K.s
    rw [← q.val.property.choose_spec]
    symm
    apply QuotientGroup.eq.mpr
    rw [inv_mul_cancel_left]
    exact q.val.property.choose.property
  let T := rootTower ρ S
  let B : Node S := ⟨S, Set.Subset.rfl⟩
  have : IsEmpty (T.proper B) := by
    refine ⟨fun q => (T.decrease B q).not_ge ?_⟩
    change S.ncard ≤ (T.child B q).val.ncard
    exact Set.ncard_le_ncard (T.child B q).property
  have hc : K.coefficient q₀ = 1 := by
    rw [EndoscopicLifts.coefficient, EndoscopicLifts.ambientIndex, idx]
    exact div_self (by exact_mod_cast hn)
  have hb : H.coset.node ⊥ q₀.val = B := Subtype.ext (h.node_bot H _)
  change (∑ q : K.inducedElliptic, (K.coefficient q : ℂ) * T.stable f (H.coset.node ⊥ q.val)) = f B
  rw [Fintype.sum_eq_single q₀ (fun q hq => (hq (uniq q)).elim), hc, Rat.cast_one, one_mul,
    hb, T.stable_leaf]

theorem evaluate_zero (N : h.Interval) (f : Node S → ℂ)
    (hf : ∀ R, (h.cuts E).Admits N R → f R = 0) :
    H.coset.evaluate f N = 0 := by
  have hz (R : Node S) (hr : (h.cuts E).Admits N R) : (rootTower ρ S).stable f R = 0 := by
    apply (originalSystem D ρ).stable_of_reconstruct ((h.cuts E).Admits N)
      (fun _ ht q => ht.step q) f (fun _ => 0) _ _ hr
    intro B hb
    simp [CorootSystem.reconstruct, EndoscopicLifts.expand, hf B hb]
  change (∑ q : (H.coset.lifts N).inducedElliptic, ((H.coset.lifts N).coefficient q : ℂ) *
    (rootTower ρ S).stable f (H.coset.node N q.val)) = 0
  exact Finset.sum_eq_zero fun q _ => mul_eq_zero_of_right _ (hz _ (H.admitted N q))

/-- Ordinary values supported on the base subsystem. -/
def baseTable (S : Set D.I) (z : ℂ) (R : Node S) : ℂ := if R.val = S then z else 0

theorem evaluate_baseTable (he : InvariantFrame σ e) (z : ℂ) (N : h.Interval) :
    H.coset.evaluate (baseTable (D := D) S z) N = if N = ⊥ then z else 0 := by
  split_ifs with hn
  · rw [hn, h.evaluate_bot H]
    exact ite_eq_left rfl
  · apply h.evaluate_zero H
    intro R hr
    apply ite_eq_right
    intro ha
    have ht : R = ⟨S, Set.Subset.rfl⟩ := Subtype.ext ha
    subst R
    exact hn (h.admits_unique he hr (h.admits_base E))

end InvariantCut

theorem InducedDatum.nodeAt_eq_base {R : Node S} (F : InducedDatum ρ R)
    {k : InvariantCut F.η F.T} (B : k.Interval) :
    (F.nodeAt B).val = S ↔ B = ⊥ := by
  constructor
  · intro hb
    apply le_bot_iff.mp
    change B.roots ⊆ F.T
    exact fun i hi => (F.roots i).mpr (hb.subset
      (show (F.index i).val ∈ (F.nodeAt B).val from ⟨i, hi, rfl⟩))
  · rintro rfl
    exact F.push_base

def LeviBlock.ConstantOfMass {ι : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι]
    {G : LeviSpaces ι V} {T : LeviRootRow G ⊤} (B : LeviBlock.{w,x,y} T) (z : ℂ) : Prop :=
  B.block.ConstantHeights T.R ∧ B.block.mass = z

namespace RootInduction.LocalData.Auxiliary
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {A : InducedDiagram E} {L : E.LocalData A π e} {p : ℕ} [Fact p.Prime] [CharP F p]
  {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
  {hc : E.HasChamber} {he : InvariantFrame σ e}
  (X : L.Auxiliary.{u,x,y} hw hg hc he)

/-- Only the base has nonzero value, with the same mass in all systems. -/
def comparisonOfBase (z : ℂ) (hz : z ≠ 0)
    (ho : ∀ N, X.remove.value N = if N = ⊥ then z else 0)
    (hi : ∀ i B, (X.induced i).value B = if B = ⊥ then z else 0)
    (hl : ∀ N hn R hr B, (X.lower N hn R hr).value B = if B = ⊥ then z else 0) :
    X.Comparison where
  values := InvariantCut.baseTable (D := D) S z
  induced i B := by
    simp only [hi, InvariantCut.baseTable, (A i).nodeAt_eq_base]
  lower N hn R hr B := by
    simp only [hl, InvariantCut.baseTable, (L.lowerModel hw hg hc N R hr).datum.nodeAt_eq_base]
  expansion N := (ho N).trans
    (L.C.invariantCut.evaluate_baseTable (L.C.invariantCut.centers L.C.leviDirections hc he)
      he z N).symm
  nonzero := by rw [ho, ite_eq_left rfl]; exact hz

/-- A test directly on the measured blocks. Constancy is required only on
the contributing support, and the common mass can be any nonzero scalar. -/
def comparisonOfConstant (z : ℂ) (hz : z ≠ 0)
    (ho : X.remove.ConstantOfMass z)
    (hi : ∀ i, (X.induced i).ConstantOfMass z)
    (hl : ∀ N hn R hr, (X.lower N hn R hr).ConstantOfMass z) :
    X.Comparison :=
  X.comparisonOfBase z hz
    (fun N => by rw [X.remove.value_of_constant ho.1, ho.2])
    (fun i B => by rw [(X.induced i).value_of_constant (hi i).1, (hi i).2])
    (fun N hn R hr B => by
      rw [(X.lower N hn R hr).value_of_constant (hl N hn R hr).1, (hl N hn R hr).2])

/-- The one-point model for an auxiliary factor of mass `z`. -/
def point (L : E.LocalData A π e) (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber) (he : InvariantFrame σ e)
    (z : ℂ) : L.Auxiliary.{u,x,y} hw hg hc he where
  remove := LeviBlock.point _ z
  induced _ := LeviBlock.point _ z
  lower _ _ _ _ := LeviBlock.point _ z

def comparisonPoint (L : E.LocalData A π e) (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber) (he : InvariantFrame σ e)
    (z : ℂ) (hz : z ≠ 0) : (point.{u,x,y} L hw hg hc he z).Comparison :=
  comparisonOfBase _ z hz (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)

end RootInduction.LocalData.Auxiliary

end Langlands.Endoscopy.Weighted
