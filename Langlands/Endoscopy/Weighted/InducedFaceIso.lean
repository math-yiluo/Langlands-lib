import Langlands.Endoscopy.Weighted.LocalBlockPeeling
import Langlands.Endoscopy.Weighted.LocalFaceIso

/-! # Matching the retained local models under restriction of induced data -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry GroupScheme Nonstandard CentralProjection

universe u x y a b c v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {E : RootInduction ρ σ S M}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {R : Node S}

omit [Finite Γ] [FiniteDimensional ℝ V] in
/-- Both relative spaces in an induced restriction are the same embedded subspace. -/
theorem InducedDatum.relative_nodeAt (B : InducedDatum ρ R) {k : InvariantCut B.η B.T}
    (A : k.Interval) (C : InducedDatum ρ (B.nodeAt A)) (e : V ≃ₗ[ℝ] RealCocharacters D) :
    relativeFlat (B.frame e) B.η B.T A.roots =
      relativeFlat (C.frame e) C.η C.T Set.univ := by
  have ht : C.pushRoots Set.univ = (B.nodeAt A).val := by
    have h := C.push_pull Set.univ
    rw [Set.inter_univ] at h
    exact h
  rw [relativeFlat, relativeFlat, B.flat_push, B.flat_push, C.flat_push, C.flat_push,
    B.push_base, C.push_base, ht]
  rfl

namespace InducedBlocks

/-- A retained block in the induced recursion, presented as the standard
local family with trivial character at the restricted parameter. -/
structure KeptModel (B : InducedBlocks.{u,x,y} ρ R e) (b : RegularParameter π ρ S) where
  C : LocalLevi π B.datum.η B.datum.T
  U : LocalLieFamily C (B.datum.frame e)
  pinning : C.Integral
  standard : U.Standard
  keep : B.keep = U.leviBlock pinning B.directions B.invariant
    (B.datum.restrict.map b) (fun _ => 1)

namespace KeptModel

variable {B : InducedBlocks.{u,x,y} ρ R e} {b : RegularParameter π ρ S}
  (K : B.KeptModel b) (A : B.directions.cut.Interval)
  {B' : InducedBlocks.{u,x,y} ρ (B.datum.nodeAt A) e} (K' : B'.KeptModel b)

/-- Use any direction cutting out this Levi. The chart comparison takes
place before the projection to the relative space. -/
def Matches : Prop :=
  ∃ (ν : cocharacterLattice K.C.P.torus) (hv : (K.C.direction ν).zeros = A.roots)
    (T : K.U.FaceIso K.pinning ν (A.contains.trans hv.ge) (B.datum.restrict.map b)
      K'.U (B'.datum.restrict.map b)), T.Heights

theorem value (h : K.Matches A K') : B'.keep.value ⊤ = B.keep.value A := by
  obtain ⟨ν, hv, T, ht⟩ := h
  have hf : relativeFlat (B.datum.frame e) B.datum.η B.datum.T (K.C.direction ν).zeros =
      relativeFlat (B'.datum.frame e) B'.datum.η B'.datum.T Set.univ := by
    rw [hv]
    exact B.datum.relative_nodeAt A B'.datum e
  rw [K'.keep, K.keep, LocalLieFamily.leviBlock_value_top]
  exact (T.value K.standard K'.standard hf ht (fun _ => 1) (fun _ => 1) (fun _ => rfl)).trans
    (K.U.faceLeviValue_eq_localLeviValue K.pinning ν (A.contains.trans hv.ge)
      (B.datum.restrict.map b) (fun _ => 1) A hv)

end KeptModel
end InducedBlocks

namespace InducedBlockFamily

variable {h : InvariantCut σ M} (I : InducedBlockFamily.{u,x,y} h E e)
  (he : InvariantFrame σ e) {b : RegularParameter π ρ S}

/-- The geometric comparison is needed only for strict subgroups. -/
def Matched (K : ∀ L R hr, (I.row L R hr).KeptModel b) (he : InvariantFrame σ e) : Prop :=
  ∀ L R (hr : (h.cuts E).Admits L R),
    let B := I.row L R hr
    ∀ A : B.directions.cut.Interval, A ≠ ⊤ →
      (K L R hr).Matches A (K (B.datum.liftCut h A) (B.datum.nodeAt A)
        (B.datum.nodeAt_admits h E he hr A))

def RemovedCompatible (he : InvariantFrame σ e) : Prop :=
  ∀ L R (hr : (h.cuts E).Admits L R),
    let B := I.row L R hr
    ∀ A : B.directions.cut.Interval, A ≠ ⊤ →
      (I.row (B.datum.liftCut h A) (B.datum.nodeAt A)
        (B.datum.nodeAt_admits h E he hr A)).remove.value ⊤ = B.remove.value A

theorem compatible_of_matched (K : ∀ L R hr, (I.row L R hr).KeptModel b)
    (hk : I.Matched K he) (hrm : I.RemovedCompatible he) : I.Compatible he := by
  intro L R hr B A
  by_cases hA : A = ⊤
  · subst A
    have t : ∀ L' R' (hr' : (h.cuts E).Admits L' R'), L' = L → R' = R →
        (I.row L' R' hr').keep.value ⊤ = B.keep.value ⊤ ∧
        (I.row L' R' hr').remove.value ⊤ = B.remove.value ⊤ := by
      rintro _ _ _ rfl rfl
      exact ⟨rfl, rfl⟩
    exact t _ _ _ (B.datum.liftCut_top h E he hr _) (B.datum.nodeAt_top _)
  · exact ⟨(K L R hr).value A _ (hk L R hr A hA), hrm L R hr A hA⟩

end InducedBlockFamily

namespace RootInduction.LocalData.PeelBlocks

variable {A : InducedDiagram E} {L : E.LocalData A π e} {hd : LeviDirections σ M}
  {hc : E.HasChamber} {he : InvariantFrame σ e} (T : PeelBlocks.{u,x,y} L hd hc he)
  (b : RegularParameter π ρ S)
  (hi : ∀ i, (L.Ui i).Standard)
  (hl : ∀ N hN R hr, (T.lower N hN R hr).U.Standard)

include hi hl in
/-- The actual local Lie presentations selected in the peeling construction. -/
def models (N : hd.cut.Interval) (R : Node S) (hr : (hd.cut.cuts E).Admits N R) :
    ((T.family b).row N R hr).KeptModel b := by
  classical
  by_cases hN : N = ⊤
  · let i : E.Row := ⟨R, by rw [← (hd.cut.cuts E).admits_top, ← hN]; exact hr⟩
    have hrow : (T.family b).row N R hr = T.topRow b i := by
      simp only [family, dite_eq_left hN, i]
    rw [hrow]
    exact ⟨L.Ci i, L.Ui i, T.inducedPinning i, hi i, rfl⟩
  · let J := T.lower N hN R hr
    have hrow : (T.family b).row N R hr = J.blocks b := by
      simp only [family, dite_eq_right hN, J]
    rw [hrow]
    exact ⟨J.C, J.U, J.pinning, hl N hN R hr, rfl⟩

/-- Cancel the removed block using the geometric restrictions at the retained place. -/
theorem equation_of_matched {Place : Type*} (P : PlacePartition Place)
    (hk : (T.family b).Matched (T.models b hi hl) he)
    (hm : (T.family b).RemovedCompatible he)
    (hw : ∀ N, T.original b P P.whole N = T.expansion b P P.whole N)
    (hr : ∀ N, T.original b P P.remove N = T.expansion b P P.remove N)
    (hn : T.remove.value ⊥ ≠ 0) : L.Equation b :=
  T.equation b P ((T.family b).compatible_of_matched he _ hk hm) hw hr hn

end RootInduction.LocalData.PeelBlocks
end Langlands.Endoscopy.Weighted
