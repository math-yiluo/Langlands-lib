import Langlands.Endoscopy.Weighted.PairedTraceScale
import Langlands.Endoscopy.Weighted.FineStableReconstruction

/-! # Recovering the fine trace at a Levi from the ordinary counts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.Cuts.Centers
open Nonstandard CentralProjection

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : LeviSpaces ι V} {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut}
  {M : Set D.I} {h : IsLevi D σ M} {C : (trivial h).Cuts ι} (H : C.Centers G)

/-- Ordinary and fine traces for the trivial induction at one Levi, with the
refining groups identified with the neutral subgroups of the fixed centers. -/
structure FaceTraces (L : ι) where
  data : H.coset.TraceData L
  nodes : data.NodeTraces
  bottom : data.Z.V = dualNeutral D (C.Z ⊥)
  upper : data.R.U = dualNeutral D (C.Z L)

namespace FaceTraces
variable {H} {L : ι} (T : H.FaceTraces L)
  {W : Type*} [AddCommGroup W] (P : CenterPresentation ι D.Y W) (hz : ∀ i, P.center i = C.Z i)
  (K : AddSubgroup W)

/-- The fine trace of the original root set in this Levi. -/
def value : ℂ := T.nodes.fine (C.face L).roots

/-- The normalization left after removing the twist index and the reciprocal
covolume expressed in units of `K`. -/
def factor : ℂ :=
  T.data.c / T.data.Z.V.relIndex T.data.Z.W / K.relIndex (P.saturatedImage L)

theorem factor_ne_zero (hk : K.relIndex (P.saturatedImage L) ≠ 0) : T.factor P K ≠ 0 :=
  div_ne_zero (div_ne_zero T.data.nonzero (Nat.cast_ne_zero.mpr T.data.Z.stableFinite))
    (Nat.cast_ne_zero.mpr hk)

theorem eligible_iff (R : Node M) : T.data.Eligible R ↔ C.Admits L R := by
  refine ⟨fun hr => hr.1, fun hr => ⟨hr, T.data.R.le.trans (C.le_center hr), ?_⟩⟩
  exact Subgroup.relIndex_ne_zero_trans T.data.R.finiteIndex (C.elliptic hr)

theorem value_eq {q d : ℕ} (hq : q ≠ 0) {J : Node M → ℂ}
    (ho : T.nodes.Ordinary q d J) (ht : T.nodes.Decomposition q d) :
    T.value = T.data.nodeScale q d (C.face L).roots *
      (rootTower σ M).stable J (C.face L).roots := by
  have hs := (originalSystem D σ).stable_of_reconstruct T.data.Eligible
    (fun R hr a => T.data.eligible_child R hr a.val) J (T.nodes.normalized q d)
    (T.nodes.reconstruct hq ho ht)
  have he := (T.eligible_iff _).mpr (C.admits_roots L)
  have hv : (rootTower σ M).stable J (C.face L).roots = T.nodes.normalized q d (C.face L).roots :=
    hs _ he
  rw [hv, LeviCoset.TraceData.NodeTraces.normalized, mul_div_cancel₀ _ (T.data.nodeScale_ne hq d _ he)]
  rfl

include hz in
theorem bottom_index : T.data.Z.V.relIndex ((originalSystem D σ).center M) = P.components ⊥ := by
  rw [T.bottom, P.components_eq_neutral, hz, Z, C.base]

include hz in
theorem upper_index : T.data.R.U.relIndex ((originalSystem D σ).center (C.face L).roots.val) =
    P.components L := by
  rw [T.upper, P.components_eq_neutral, hz]
  rfl

private theorem rearrange (a b i j k r : ℂ) (hr : r ≠ 0) :
    a * b * i / (k * j) = a / k / r * b * (r * i / j) := by
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = a * b * i * (k⁻¹ * j⁻¹) * (r⁻¹ * r) := by rw [inv_mul_cancel₀ hr, mul_one]
    _ = _ := by ring

include hz in
theorem fine_count (hk : K.relIndex (P.saturatedImage L) ≠ 0) {q d : ℕ} (hq : q ≠ 0)
    {J : Node M → ℂ} (ho : T.nodes.Ordinary q d J) (ht : T.nodes.Decomposition q d) :
    T.value = T.factor P K * (q : ℂ) ^ (d * (C.face L).roots.val.ncard) * P.traceScale K L *
      (rootTower σ M).stable J (C.face L).roots := by
  rw [T.value_eq hq ho ht, LeviCoset.TraceData.nodeScale, T.bottom_index P hz, T.upper_index P hz]
  exact congrArg (· * (rootTower σ M).stable J (C.face L).roots)
    (rearrange _ _ _ _ _ _ (Nat.cast_ne_zero.mpr hk))

end FaceTraces
end Langlands.Endoscopy.Weighted.RootInduction.Cuts.Centers

namespace Langlands.Endoscopy.Weighted.PairedCut
open Nonstandard RootInduction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable {Γ : Type*} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}
  (hd : LeviDirections ρ.first M.first) (he : InvariantFrame ρ.first e)

local notation "I" => interval M hd
local notation "S" => splitting M hd he

/-- A pair of systems of traces on the full interval. -/
structure TracePair where
  left : ∀ L, ((I).centers₁ (S).first (S).complements).FaceTraces L
  right : ∀ L, ((I).centers₂ (S).second LinearIsometry.id (S).identity (S).complements).FaceTraces L

namespace TracePair
variable {hd he} (U : TracePair (M := M) hd he)

def Ordinary (q d : ℕ) (T : Table M) : Prop := ∀ L,
  (U.left L).nodes.Ordinary q d T.left ∧ (U.right L).nodes.Ordinary q d T.right

def Decomposition (q d : ℕ) : Prop := ∀ L,
  (U.left L).nodes.Decomposition q d ∧ (U.right L).nodes.Decomposition q d

def Compatible : Prop := ∀ L,
  (U.left L).factor (I).first ((I).commonLattice L) =
  (U.right L).factor (I).second ((I).commonLattice L)

private theorem first_index (L : hd.cut.Interval) :
    ((I).commonLattice L).relIndex ((I).first.saturatedImage L) ≠ 0 := by
  apply AddSubgroup.relIndex_ne_zero_trans _ ((I).first.index_ne_zero L)
  rw [PairedInterval.commonLattice, AddSubgroup.inf_relIndex_left]
  exact ((I).commensurable L).1.relIndex_ne_zero

private theorem second_index (L : hd.cut.Interval) :
    ((I).commonLattice L).relIndex ((I).second.saturatedImage L) ≠ 0 := by
  apply AddSubgroup.relIndex_ne_zero_trans _ ((I).second.index_ne_zero L)
  rw [PairedInterval.commonLattice, AddSubgroup.inf_relIndex_right]
  exact ((I).commensurable L).2.relIndex_ne_zero

/-- Compare the two matching root sets only at the fine trace level. The
ordinary counts and decompositions are separate on the two sides. -/
theorem matches_of_counts {q d : ℕ} (hq : q ≠ 0) {T : Table M} (ho : U.Ordinary q d T)
    (ht : U.Decomposition q d) (hc : U.Compatible)
    (hf : ∀ L, (U.left L).value = (U.right L).value) : T.Matches hd := by
  refine T.matches_of_fineCounts hd (d := d) (c := fun L =>
    (U.left L).factor (I).first ((I).commonLattice L)) (f := fun L => (U.left L).value) hq ?_ ?_
  · intro L
    exact (U.left L).factor_ne_zero _ _ (first_index L)
  intro L
  constructor
  · exact (U.left L).fine_count _ (I).first_center _ (first_index L) hq (ho L).1 (ht L).1
  · dsimp only
    rw [hf L, hc L]
    exact (U.right L).fine_count _ (I).second_center _ (second_index L) hq (ho L).2 (ht L).2

end TracePair
end Langlands.Endoscopy.Weighted.PairedCut
