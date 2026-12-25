import Langlands.Endoscopy.CoTempered.StarJacquetTable

/-! # Bounded shortening and the Jacquet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Packet.BlockProjection
open scoped Classical
universe t v k i g r o a w u

namespace StarTableData
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}

private theorem degree_sum (x : Key K) (h : (B.P x).bad = 0) :
    x.G.degree = ∑ j, (B.P x).family.dim j := by
  rw [← B.degree, ECR.Parameter.blocks, Catalog.dimension, Catalog.expand, h]
  simp only [zero_add, Multiset.map_zero, add_zero, Multiset.map_map]
  rfl

/-- Each surviving block injects into a source block of at least its dimension. -/
theorem degree_le {M : TableLabels B W} {σ : TableOcc B} {ρ : W} {d : ℕ}
    (C : TableShortening M σ ρ d) : C.key.G.degree ≤ σ.key.G.degree := by
  rw [degree_sum C.key C.good, degree_sum σ.key σ.good]
  calc
    _ ≤ ∑ j, (B.P σ.key).family.dim (C.row.f j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [C.row.after, C.row.before]
      apply Nat.mul_le_mul_left
      unfold shortenLabel
      split
      · rename_i he
        rw [he]
        exact Nat.sub_le _ _
      · exact le_rfl
    _ = ∑ j ∈ Finset.univ.map C.row.f, (B.P σ.key).family.dim j :=
      (Finset.sum_map _ C.row.f (B.P σ.key).family.dim).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem pairings {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    (h : StarTablePairings L G) : StarTablePairings (StarBounded.cut G.degree L) G := by
  intro H le φ temp
  obtain ⟨hi,hs⟩ := h H le φ temp
  constructor
  · exact fun _ _ e => Subtype.ext (hi e)
  · intro χ
    obtain ⟨j,hj⟩ := hs χ
    exact ⟨⟨j,le⟩,hj⟩

private theorem pairingAt {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    (h : StarTablePairings L G) (x : Key K) (le : x.G.degree ≤ G.degree)
    (t : x.G.Tempered x.ψ) : (L.table K).PairingBijection x := by
  obtain ⟨H,rfl,φ⟩ := x
  exact h H le φ t

end StarTableData

/-- The Jacquet table on the cut assignment, with the prescribed labels and
operators and the penultimate derivative at a vanishing odd power. -/
theorem starJacquetTable : StarJacquetTableStatement.{t,v,k,i,g,r,o,a,w,u} := by
  intro spectral ind crit V _ _ L G K ht hb hs
  obtain ⟨code,hgood⟩ := spectral L G K ht hs
  have bij := StarTableData.pairings hb
  refine ⟨bij,hgood,?_⟩
  intro E _ _ W _ M A
  let B := (StarBounded.cut G.degree L).table K
  have top (σ : TableOcc B) (ρ : W) (d : ℕ) (hd : 2 ≤ d) (hm : (ρ,d) ∈ σ.param M) :
      Nonempty ((tableSpectrum B M code A.jac).Top.{w,max o t,max (r+1) g v,i,o,max g (r+1)} σ ρ d) := by
    obtain ⟨H⟩ := A.powers σ ρ d hd hm
    have hσ : σ.key.G.degree ≤ G.degree := σ.occ.property
    have hc := (StarTableData.degree_le H.cut).trans hσ
    exact ⟨H.cut.topOfSupported code A.jac A.actual H.route H.integral
      (StarTableData.pairingAt bij _ hσ σ.tempered).1
      (StarTableData.pairingAt bij _ hc H.cut.tempered) (ind.2 B _) H.twist H.supported⟩
  let T : JacquetTable B W := ⟨M,code,A.jac,top⟩
  refine ⟨T,rfl,rfl,T.previous_of_restrict ?_ (A.restrictions code)⟩
  exact crit T.spectrum (fun σ b d _ _ => TableOcc.gen_sq T.L σ b d) T.top

end Langlands.Endoscopy.CoTempered
