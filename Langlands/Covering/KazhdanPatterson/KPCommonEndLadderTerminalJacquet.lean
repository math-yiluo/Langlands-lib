import Langlands.Covering.KazhdanPatterson.KPCommonEndSegmentLadder
import Langlands.Covering.KazhdanPatterson.KPRankwiseJacquetTensors
import Langlands.Covering.KazhdanPatterson.KPSegmentTerminalJacquet
import Langlands.Covering.KazhdanPatterson.KPTerminalGeometricPiece

/-! # Terminal Jacquet factors for a common-end ladder -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General Geometric
open GeneralLinear (BlockShape)
open CuspidalSupport.LeviAdmissibility (oneBlock)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection
    ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

private abbrev Segment := KPCuspidalSegment.{u, u} hn hA K H c D ε

local notation "Seg" => (Segment (hn := hn) (hA := hA) (K := K) (H := H) (c := c)
  (D := D) (ε := ε))
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

private theorem terminalPieceIndex_succ_val {r : ℕ} (B : BlockShape r) (d : ℕ) (hd : 0 < d)
    (hsize : ∀ i, d ≤ B.size i) (i : Fin B.length) :
    (terminalPieceIndex B d hd hsize i).val + 1 =
      (terminalBlockRefinement B d hd hsize i).length := by
  let a : Fin (B.size i) := ⟨B.size i - d, Nat.sub_lt (B.positive i) hd⟩
  change (fun U : BlockShape (B.size i) => (blockIndex U a).val + 1 = U.length)
    (terminalBlockRefinement B d hd hsize i)
  by_cases h : d < B.size i
  · rw [terminalBlockRefinement, dite_eq_left h]
    exact congrArg (fun j : Fin 2 => j.val + 1)
      ((blockIndex_ofPair_eq_one_iff _ _ _ a).mpr le_rfl)
  · rw [terminalBlockRefinement, dite_eq_right h]
    exact congrArg (· + 1)
      (Nat.lt_one_iff.mp (blockIndex (oneBlock (B.size i) (B.positive i)) a).isLt)

private theorem terminalBlockRefinement_eq_of_segment_rank {r : ℕ}
    (L : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (d : ℕ) (hd : 0 < d) (hle : ∀ i, d ≤ L.shape.size i) (i : Fin L.length)
    (hrank : d = (L.segments i).val.rank) :
    terminalBlockRefinement L.shape d hd hle i = (L.segments i).terminalMemberSplitShape := by
  subst d
  let Γ := L.segments i
  let m := Γ.val.length
  let d := Γ.val.rank
  by_cases hm : 1 < m
  · have hs : d < L.shape.size i := by
      change d < m * d
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hm Γ.val.rank_pos
    let a := BlockShape.ofPair (L.shape.size i - d) d (Nat.sub_pos_of_lt hs)
      Γ.val.rank_pos (Nat.sub_add_cancel (hle i))
    let q := m - 1
    let t := m - q
    have hq : 0 < q := by dsimp [q]; omega
    have ht : 0 < t := by dsimp [t, q]; omega
    let b := Γ.val.splitShape q t hq ht (Nat.add_sub_cancel' (Nat.sub_le m 1))
    have ha : terminalBlockRefinement L.shape d Γ.val.rank_pos hle i = a := by
      unfold terminalBlockRefinement
      exact dite_eq_left hs
    have hb : Γ.terminalMemberSplitShape = b := by
      unfold KPCuspidalSegment.terminalMemberSplitShape
      exact dite_eq_left hm
    have hab : a = b := by
      refine BlockShape.ext_of_size (B₁ := a) (B₂ := b) rfl ?_
      rintro ⟨j, hj⟩
      change j < 2 at hj
      interval_cases j
      · change m * d - d = (m - 1) * d
        rw [Nat.sub_mul, one_mul]
      · change d = (m - (m - 1)) * d
        have ht' : m - (m - 1) = 1 := by omega
        rw [ht', one_mul]
    exact ha.trans (hab.trans hb.symm)
  · have hm' : m = 1 := by
      have hpos : 0 < m := Γ.val.length_pos
      omega
    have hs : ¬ d < L.shape.size i := by
      change ¬ d < m * d
      rw [hm', one_mul]
      exact lt_irrefl d
    let a := oneBlock (L.shape.size i) (L.shape.positive i)
    have ha : terminalBlockRefinement L.shape d Γ.val.rank_pos hle i = a := by
      unfold terminalBlockRefinement
      exact dite_eq_right hs
    have hb : Γ.terminalMemberSplitShape = a := by
      unfold KPCuspidalSegment.terminalMemberSplitShape
      exact dite_eq_right hm
    exact ha.trans hb.symm

namespace KPCuspidalSegment

variable (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (b : ℤ) (k : ℕ)

local notation "L" => KPCuspidalSegment.commonEndLadder (hn := hn) Δ b k
local notation "B" => KPMultisegmentOrdering.shape (hn := hn) L
local notation "d₀" => Δ.val.rank

/-- Every block of the ladder has degree at least the degree of one cuspidal member. -/
theorem rank_le_commonEndLadder_blockSize (i : Fin (B).length) : d₀ ≤ (B).size i :=
  Nat.le_mul_of_pos_left d₀ (Nat.succ_pos i.val)

/-- The refinement that isolates the last cuspidal member in each ladder segment. -/
def commonEndLadderTerminalRefinement : BlockRefinement B :=
  terminalBlockRefinement B d₀ Δ.val.rank_pos (Δ.rank_le_commonEndLadder_blockSize b k)

local notation "S" => Δ.commonEndLadderTerminalRefinement b k

/-- The row of the ladder refinement is the terminal split of that segment. -/
theorem commonEndLadderTerminalRefinement_eq (i : Fin (B).length) :
    S i = ((L).segments i).terminalMemberSplitShape :=
  terminalBlockRefinement_eq_of_segment_rank L d₀ Δ.val.rank_pos
    (Δ.rank_le_commonEndLadder_blockSize b k) i rfl

end KPCuspidalSegment

namespace KPMultisegmentOrdering

variable {r : ℕ} (L : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
  (d : ℕ) (hd : 0 < d) (hsize : ∀ i, d ≤ L.shape.size i)

local notation "B" => L.shape
local notation "S" => terminalBlockRefinement B d hd hsize
local notation "C" => BlockShape.flatten B S
local notation "terminalIndex" => terminalPieceIndex B d hd hsize

variable [NeZero n]

set_option maxHeartbeats 60000 in
/-- Under the rankwise Jacquet length formula, the relative Jacquet module on
the terminal refinement has a genuine tensor presentation with the common final
weak class at every terminal index, provided the rows are the terminal splits. -/
theorem exists_genuineTensor_terminalRefinementJacquet
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hExists : ∀ Γ : Seg, ∃ (ω : Subgroup.center (𝒢 Γ.val.degree).Extension →* ℂˣ)
      (Z : KPFamilyRep K H c ε D Γ.val.degree), IsKPSegmentSocle hn hA K H c D ε Γ.val ω Z)
    (hk : 0 < (B).length)
    (hShape : ∀ i : Fin (B).length, S i = (L.segments i).terminalMemberSplitShape)
    (x : KPWeakClass hn K H c D ε)
    (hLast : ∀ i : Fin (B).length,
      (L.segments i).memberWeakClass ((L.segments i).val.length - 1) = x)
    (m : KPShapeComparison (K := K) (H := H) (c := c) B) (hm : ∀ g, m.cochain g = 1)
    (π : ∀ i : Fin (B).length, KPFamilyRep K H c ε D ((B).size i))
    (hπ : ∀ i, ∃ ωᵢ, IsKPSegmentSocle hn hA K H c D ε (L.segments i).val ωᵢ (π i))
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε
      (fun i => K ((B).size i)) H c m hA (fun i => D ((B).size i)) hk π ω τ)
    (hLength : (letI := (D r).topology;
      repLength ((refinedCoveredFineJacquetFunctor B S (𝒢 r) (D r) hn).obj τ.obj).representation) =
      ∏ i : Fin (B).length, (letI := (D ((B).size i)).topology;
        repLength ((kpNormalizedJacquet (𝒢 ((B).size i)) (D ((B).size i)) hn ε (S i)).obj
          (π i)).obj.representation)) :
    ∃ (m₀ : KPShapeComparison (K := K) (H := H) (c := c) C)
      (hC : 0 < (C).length)
      (X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε C)
      (α : ∀ j : Fin (C).length, KPFamilyRep K H c ε D ((C).size j))
      (hα : ∀ j, letI := (D ((C).size j)).topology; (α j).obj.IsIrreducible)
      (ω₀ : Subgroup.center (𝒢 r).Extension →* ℂˣ),
      (∀ g, m₀.cochain g = 1) ∧
      (letI := (D r).topology;
        Nonempty ((refinedCoveredFineJacquetFunctor B S (𝒢 r) (D r) hn).obj τ.obj ≅ X.obj)) ∧
      IsGenuineMetaplecticTensorProduct C n (𝒢 r) hn (D r) ε
        (fun j => K ((C).size j)) H c m₀ hA (fun j => D ((C).size j)) hC α ω₀ X ∧
      HasKPTerminalRefinementWeakClass hn K H c D ε B d hd hsize α hα x := by
  have hr : 0 < r := L.pos_of_length_pos hk
  have hC := CuspidalSupport.length_pos_of_pos C hr
  have hS (i : Fin (B).length) := CuspidalSupport.length_pos_of_pos (S i) ((B).positive i)
  let e (i : Fin (B).length) := hcalc.mapData ((B).size i) ((B).positive i) (S i)
  let mᵢ (i : Fin (B).length) := (e i).choose
  have hmᵢ (i : Fin (B).length) := (e i).choose_spec
  let e₀ := hcalc.mapData r hr C
  let hrow (i : Fin (B).length) :=
    KPCuspidalSegment.exists_genuineTensor_terminalMemberJacquet hcalc hExists
      (L.segments i) (hπ i).choose_spec
      (S i) (hS i) (hShape i) (terminalIndex i) (terminalPieceIndex_succ_val B d hd hsize i)
      (mᵢ i) (hmᵢ i)
  let β (i : Fin (B).length) := (hrow i).choose
  let hβ (i : Fin (B).length) := (hrow i).choose_spec.choose
  let ωᵢ (i : Fin (B).length) := (hrow i).choose_spec.choose_spec.choose
  have hTensor (i : Fin (B).length) := (hrow i).choose_spec.choose_spec.choose_spec.1
  have hTerminal (i : Fin (B).length) := (hrow i).choose_spec.choose_spec.choose_spec.2
  have hblock : HasKPRankwiseJacquetTensors hn K H c D ε hA B S mᵢ hS π β :=
    fun i => ⟨ωᵢ i, hTensor i⟩
  have hlen := hLength.trans (Finset.prod_eq_one fun i _ =>
    repLength_eq_one_iff.mpr (hTensor i).1)
  let out :=
    exists_genuineTensor_refinedJacquet_of_rankwise hn K H c D ε hA B S mᵢ hS π β hfac
      m e₀.choose hk hC hm hmᵢ e₀.choose_spec τ ω hτ hβ hblock hlen
  let X := out.choose
  let α := out.choose_spec.choose
  let hα := out.choose_spec.choose_spec.choose
  let hCentral := out.choose_spec.choose_spec.choose_spec
  let ω₀ := hCentral.choose
  have hout := hCentral.choose_spec
  exact ⟨e₀.choose, hC, X, α, hα, ω₀, e₀.choose_spec, hout.1, hout.2.1,
    fun i => (hout.2.2 i (terminalIndex i)).trans ((hTerminal i).trans (hLast i))⟩

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
