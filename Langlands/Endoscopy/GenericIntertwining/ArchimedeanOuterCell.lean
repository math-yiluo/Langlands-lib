import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGenericPosition
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalConjugationProof

/-! # Recovering the outer cell of a minimal refinement -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean
open private positiveRoots_conjugate_iff from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P B : ParabolicPair R} {Q : ParabolicPair P.zeroLevi}

/-- The opposite outer chamber is a face of the opposite refined chamber. -/
theorem refinementOppositeFace (Q : ParabolicPair P.zeroLevi) :
    (P.refinement Q).oppositePair.StandardFace P.oppositePair where
  splitPart_le := by
    change P.splitPart ≤ (P.refinement Q).splitPart
    rw [P.refinement_splitPart]
    exact le_sup_right
  regular_mem := by
    intro α hα
    rw [(P.refinement Q).positiveRoots_oppositePair] at hα
    obtain ⟨β,hβ,rfl⟩ := hα
    have he : (⟨P.oppositePair.regular,by
      change -P.regular ∈ (P.refinement Q).splitPart
      rw [P.refinement_splitPart]
      exact Submodule.mem_sup_right (P.splitPart.neg_mem P.regular_mem)⟩ :
        (P.refinement Q).oppositePair.splitPart) = -P.refinementSplitEquiv Q (0,P.regularElement) := by
      apply Subtype.ext
      change -P.regular = -((P.refinementSplitEquiv Q (0,P.regularElement)) : 𝔸)
      rw [P.coe_refinementSplitEquiv, Submodule.coe_zero, zero_add]
      rfl
    rw [he,LinearMap.neg_apply,map_neg,neg_neg]
    rcases (P.pos_regularElement_refinement_iff Q hβ.1.2).mp hβ.2 with hl|⟨hz,_⟩
    · exact hl.le
    · exact hz.ge

/-- Conjugation by a compact Levi element fixes the outer face. -/
theorem compactLeviFace (s : B.StandardFace P) (k : R.maximalCompact) (hk : (k : G) ∈ P.leviSubgroup) :
    (B.compactConjugate k).StandardFace P where
  splitPart_le := fun x hx => ⟨x,s.splitPart_le hx,P.mem_leviSubgroup.mp hk x hx⟩
  regular_mem := by
    intro α ha
    have hs : B.splitPart.map (R.ad (k : G)) = (B.compactConjugate k).splitPart := rfl
    let e := ParabolicPair.conjugateSplitEquiv B hs
    obtain ⟨β,rfl⟩ := e.symm.dualMap.surjective α
    have hb := (positiveRoots_conjugate_iff (B.parabolicSubgroup_compactConjugate k) hs β).mp ha
    let H : B.splitPart := ⟨P.regular, s.splitPart_le P.regular_mem⟩
    have he : (e H : 𝔸) = P.regular := P.mem_leviSubgroup.mp hk _ P.regular_mem
    let H' : (B.compactConjugate k).splitPart := ⟨P.regular,⟨H,H.property,he⟩⟩
    change 0 ≤ β (e.symm H')
    rw [show H' = e H from Subtype.ext he.symm, e.symm_apply_apply]
    exact s.regular_mem β hb

private theorem radical_refinement (Q : ParabolicPair P.zeroLevi) :
    P.oppositePair.nilradicalSubgroup ≤ (P.refinement Q).oppositePair.nilradicalSubgroup := by
  rw [← P.coverNbar_id, ← (P.refinement Q).coverNbar_id]
  exact fun g hg => (CellProduct.refinement_opposite_iff Q g).mpr
    ⟨1,Subgroup.one_mem _,g,hg,one_mul g⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {V : Subgroup P.zeroLeviSubgroup} {ψ : V →* ℂˣ} {a : JacquetCell V} {d : JacquetCell U}

/-- Divide the full representative on the right by a compact inner representative. -/
theorem GenericCell.outer (hd : GenericCell (P.refinement Q).oppositePair (P.refinement Q) d χ)
    (y : P.zeroLeviSubgroup) (hy : y ∈ P.zeroLevi.maximalCompact) :
    ∃ c : JacquetCell U, c.long = d.long * (y : G)⁻¹ ∧ ∃ B, GenericCell B P c χ := by
  let k : R.maximalCompact := ⟨y,by
    change y ∈ R.maximalCompact.subgroupOf P.zeroLeviSubgroup
    rwa [← P.zeroLevi_maximalCompact]⟩
  let B := (P.refinement Q).oppositePair
  have h : GenericPosition B χ d.long :=
    ⟨hd.minimal,hd.compact,hd.radical,hd.continuous,hd.unitary,hd.generic⟩
  have hk : (k : G) ∈ P.oppositePair.leviSubgroup := P.zeroLeviSubgroup_le_leviSubgroup y.property
  have hs := compactLeviFace (refinementOppositeFace Q) k hk
  have hl : P.oppositePair.nilradicalSubgroup ≤ (B.compactConjugate k).nilradicalSubgroup := by
    have he : B.splitPart.map (R.ad (k : G)) = (B.compactConjugate k).splitPart := rfl
    rw [← (parabolicConjugation B _ _ (B.parabolicSubgroup_compactConjugate k) he).1]
    intro n hn
    rw [Subgroup.mem_map_equiv]
    exact radical_refinement Q (P.oppositePair.inv_mul_mul_mem_nilradicalSubgroup y hn)
  obtain ⟨c,hc,hg⟩ := (h.conjugate k).exists_cell hs hl
  exact ⟨c,hc,_,hg⟩

/-- An outer cell chosen independently of the character comparison. -/
def GenericCell.outerCell (hd : GenericCell (P.refinement Q).oppositePair (P.refinement Q) d χ)
    (y : P.zeroLeviSubgroup) (hy : y ∈ P.zeroLevi.maximalCompact) : JacquetCell U :=
  (hd.outer y hy).choose

theorem GenericCell.outerCell_spec (hd : GenericCell (P.refinement Q).oppositePair (P.refinement Q) d χ)
    (y : P.zeroLeviSubgroup) (hy : y ∈ P.zeroLevi.maximalCompact) :
    (hd.outerCell y hy).long = d.long * (y : G)⁻¹ ∧ ∃ B, GenericCell B P (hd.outerCell y hy) χ :=
  (hd.outer y hy).choose_spec

theorem GenericCell.minimalCells_outerCell
    (hd : GenericCell (P.refinement Q).oppositePair (P.refinement Q) d χ)
    (ha : GenericCell Q.oppositePair Q a ψ)
    (hc : ∀ (y : a.domain) (n : U), (n : G) = (d.long * (a.long : G)⁻¹) *
      ((y : P.zeroLeviSubgroup) : G) * (d.long * (a.long : G)⁻¹)⁻¹ →
      χ n = ψ (Subgroup.inclusion a.le y)) :
    MinimalCells Q a (hd.outerCell a.long ha.compact) d ψ χ := by
  obtain ⟨he,h⟩ := hd.outerCell_spec a.long ha.compact
  refine ⟨ha.minimal,⟨_,ha⟩,h,⟨_,hd⟩,?_,?_⟩
  · rw [he,inv_mul_cancel_right]
  · rwa [he]

theorem GenericCell.exists_minimalCells
    (hd : GenericCell (P.refinement Q).oppositePair (P.refinement Q) d χ)
    (ha : GenericCell Q.oppositePair Q a ψ)
    (hc : ∀ (y : a.domain) (n : U), (n : G) = (d.long * (a.long : G)⁻¹) *
      ((y : P.zeroLeviSubgroup) : G) * (d.long * (a.long : G)⁻¹)⁻¹ →
      χ n = ψ (Subgroup.inclusion a.le y)) : ∃ c, MinimalCells Q a c d ψ χ :=
  ⟨_,hd.minimalCells_outerCell ha hc⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
