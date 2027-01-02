import Langlands.Endoscopy.Classification.LocalAubertDegree

/-! # The two induction hypotheses on a single installed atlas -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable PacketTable.AubertFamily
set_option autoImplicit false
set_option maxHeartbeats 4000000
universe u v w i g r o a t l b d e
variable {W : Type u} [Group W] [TopologicalSpace W]
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The geometric and virtual inputs at one key of the table. In degree
zero the only chart condition beyond duality is the rank condition. -/
def PacketTable.AubertFamily.DegreeData {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g (t+1) r,o} K} {n : ℕ}
    (V : B.AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} n)
    (R : B.GeometricOperators.{u,v,w,i,g,r,o,t} F)
    (D : B.Transfers.{u,v,w,i,g,max g (t+1) r,o,a})
    (x : Key K) (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) : Prop :=
  V.J = B.duality R.operators.models ∧ (x.G.degree = 0 → R.ZeroRank x) ∧
  (0 < x.G.degree → (∀ y : Key K, y.G.degree = 0 → R.ZeroRank y) ∧ V.Star ∧
    V.PositiveComparisons.{u,v,w,i,g,max g (t+1) r,o,a,l,b,d,e} D.row x h c)

namespace LocalSystem
section
variable (L₀ : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W))
    (U : ∀ K, (L₀.table K).AubertFamily.{u,v,w,i,g,r,o,l} G.degree)
    (ops : ∀ K, ((U K).transfers (L₀.transfer K)).Operators)
    (C : Comparisons W)

private theorem keep_tempered {K : Option (Quadratic W)}
    (x : Key K) (temp : x.G.Tempered x.ψ)
    (old : (L₀.table K).Paired x ∧ (L₀.row.transfer K).ECR1 x ∧ (L₀.row.transfer K).ECR2 x) :
    let L := L₀.extend U ops
    (L.table K).Paired x ∧ (L.row.transfer K).ECR1 x ∧ (L.row.transfer K).ECR2 x :=
  ((U K).tempered_iff (L₀.row.transfer K) (L₀.presents K) temp).mpr old

/-- Only the character part of the strictly smaller relations is used. -/
theorem smaller_characters (hh : (L₀.row.claims C).Hypothesis1104 G)
    (K : Option (Quadratic W)) (y : Key K) (lt : y.G.degree < G.degree)
    (temp : y.G.Tempered y.ψ) :
    let D := (L₀.extend U ops).row.transfer K
    D.ECR1 y ∧ D.ECR2 y := by
  obtain ⟨H,eq,φ⟩ := y
  subst K
  exact (L₀.keep_tempered G U ops (H.key φ) temp (hh.2 H lt φ).1).2

end

variable [CharZero F]
    (L₀ : LocalSystem.{u,v,w,i,g,max g (t+1) r,o,a} W)
    (G : Index (Quadratic W))
    (U : ∀ K, (L₀.table K).AubertFamily.{u,v,w,i,g,max g (t+1) r,o,l} G.degree)
    (ops : ∀ K, ((U K).transfers (L₀.transfer K)).Operators)
    (C : Comparisons W)
    {D₀ : (L₀.table G.extension).Transfers.{u,v,w,i,g,max g (t+1) r,o,a}}
    (A₀ : Orbital.Atlas F D₀) (ha₀ : L₀.transfer G.extension = A₀.table)
    (R : ((U G.extension).extend).GeometricOperators.{u,v,w,i,g,r,o,t} F)

include ha₀

/-- The prescription and both normalizations from Hypothesis 5.1.1
on the original system, with a fixed table extension for all parameters. -/
theorem installed511 (hh : (L₀.row.claims C).Hypothesis511 G)
    (ψ : G.Param) (c : G.CoTempered ψ)
    (data : (U G.extension).installed.DegreeData.{u,v,w,i,g,r,o,a,t,l,b,d,e}
      R ((U G.extension).extendAtlas A₀).table (G.key ψ) le_rfl c) :
    let L := L₀.extend U ops
    let V := (U G.extension).installed
    (V.source (G.key ψ) le_rfl c).Prescribed V.J ∧ L.row.Character G ψ ∧
      L.PointCharacter G ψ ∧ ((L.table G.extension).packet (G.key ψ)).MultiplicityFree := by
  intro L V
  let A := (U G.extension).extendAtlas A₀
  let x := G.key ψ
  have ha : L.transfer G.extension = A.table := (U _).extendAtlas_at A₀ ha₀
  have hat : L.row.transfer G.extension = A.table.row := congrArg Transfers.row ha
  have ht := (L₀.extend_tempered U ops G).mpr ((L₀.row.boundary C G).2.1.mp hh)
  have through := L.row.temperedThrough G ht G.extension
  rw [hat] at through
  have lower (y : Key G.extension) (gap : y.G.degree + 2 ≤ x.G.degree)
      (t : y.G.Tempered y.ψ) : A.table.row.ECR1 y ∧ A.table.row.ECR2 y := by
    have le : y.G.degree ≤ G.degree := (Nat.le_add_right _ 2).trans gap
    exact ⟨(through y le t).1,(through y le t).2.1⟩
  let z := (V.source x le_rfl c).swap
  obtain ⟨he,rank,positive⟩ := data
  obtain ⟨pres,pair,h₁,h₂,p₁,p₂,m⟩ := V.at_degree R A.table he (L.presents _)
    (U _).installed_outside le_rfl c (fun _ => through) (fun _ => lower)
    (through z.original le_rfl z.tempered).2.2 rank positive
  refine ⟨pres,?_,?_,m⟩
  · change (L.table _).Paired x ∧ (L.row.transfer G.extension).ECR1 x ∧
      (L.row.transfer G.extension).ECR2 x
    rw [hat]
    exact ⟨pair,h₁,h₂⟩
  · change (L.table _).Paired x ∧ (L.transfer G.extension).PointECR1 x ∧
      (L.transfer G.extension).PointECR2 x
    rw [ha]
    exact ⟨pair,p₁,p₂⟩

/-- On the tempered locus, use the given identity for this very group.
Away from it, only smaller groups enter the connected overlap calculation. -/
theorem installed1104 (hh : (L₀.row.claims C).Hypothesis1104 G)
    (ψ : G.Param) (c : G.CoTempered ψ)
    (data : ¬ G.Tempered ψ →
      (U G.extension).installed.DegreeData.{u,v,w,i,g,r,o,a,t,l,b,d,e}
        R ((U G.extension).extendAtlas A₀).table (G.key ψ) le_rfl c) :
    let L := L₀.extend U ops
    let V := (U G.extension).installed
    let X := V.source (G.key ψ) le_rfl c
    L.row.Character G ψ ∧ L.PointCharacter G ψ ∧
      (¬ G.Tempered ψ → X.Prescribed V.J ∧
        (((L₀.table G.extension).packet X.swap.original).MultiplicityFree →
          ((L.table G.extension).packet (G.key ψ)).MultiplicityFree)) := by
  intro L V X
  let A := (U G.extension).extendAtlas A₀
  let x := G.key ψ
  by_cases temp : G.Tempered ψ
  · obtain ⟨pair,h₁,h₂⟩ := L₀.keep_tempered G U ops x temp (hh.1 ψ temp).1
    have idx := (localIndex R.endpoint).2.2.2 (L.transfer G.extension) x
    exact ⟨⟨pair,h₁,h₂⟩,⟨pair,idx.1.mpr h₁,idx.2.1.mpr h₂⟩,fun h => (h temp).elim⟩
  have ha : L.transfer G.extension = A.table := (U _).extendAtlas_at A₀ ha₀
  have hat : L.row.transfer G.extension = A.table.row := congrArg Transfers.row ha
  have lower (y : Key G.extension) (gap : y.G.degree + 2 ≤ x.G.degree)
      (t : y.G.Tempered y.ψ) : A.table.row.ECR1 y ∧ A.table.row.ECR2 y := by
    rw [← hat]
    change y.G.degree + 2 ≤ G.degree at gap
    exact L₀.smaller_characters G U ops C hh G.extension y (by omega) t
  obtain ⟨he,rank,positive⟩ := data temp
  obtain ⟨pres,pair,h₁,h₂,p₁,p₂,m⟩ := V.at_degree_characters R A.table he (L.presents _)
    (U _).installed_outside le_rfl c (fun h => (temp h).elim) (fun _ => lower) rank positive
  refine ⟨?_,?_,fun _ => ⟨pres,fun old => m ?_⟩⟩
  · change (L.table _).Paired x ∧ (L.row.transfer G.extension).ECR1 x ∧
      (L.row.transfer G.extension).ECR2 x
    rw [hat]
    exact ⟨pair,h₁,h₂⟩
  · change (L.table _).Paired x ∧ (L.transfer G.extension).PointECR1 x ∧
      (L.transfer G.extension).PointECR2 x
    rw [ha]
    exact ⟨pair,p₁,p₂⟩
  · change ((U G.extension).extend.packet X.swap.original).MultiplicityFree
    rw [(U _).extend_tempered (x := X.swap.original) X.swap.tempered]
    exact old

end LocalSystem
end Langlands.Endoscopy.Classification
