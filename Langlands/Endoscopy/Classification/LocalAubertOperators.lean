import Langlands.Endoscopy.Classification.LocalAubertTransport
import Langlands.Endoscopy.Classification.LocalRationalAubert

/-! # Realizing the connected operators on the given packet table -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet MeasureTheory SmoothRep Aubert.General.RationalPointFamily
open SmoothRep.FiniteLengthGrothendieckGroup
open scoped Classical CategoryTheory.MonObj
universe u v w i g r o l a
variable {k : Type a} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]

namespace LocalGroup.RationalChart
variable (D : RationalChart k) {L : LocalGroup.{g}} (e : D.X ≃ₜ* L.X)

/-- The actual measure induced by the packet test measure. -/
def pointMeasure : Measure D.X := L.haar.map e.symm

instance pointMeasure_haar : (D.pointMeasure e).IsHaarMeasure := e.symm.isHaarMeasure_map L.haar

variable (hc : ∀ x, x ∈ L.identity)

/-- The rational model of a group whose distinguished subgroup is the whole group. -/
def change (hc : ∀ x, x ∈ L.identity) : Change L (D.group (D.pointMeasure e)) where
  e := e.symm
  measure := ⟨e.symm.continuous.measurable, rfl⟩
  component x := iff_of_true (Subgroup.mem_top _) (hc x)

/-- The connected operator on the given packet group. -/
def atGroup (hc : ∀ x, x ∈ L.identity) : AubertModels.{g,max (a+1) r} L :=
  (D.change e hc).models (D.models.{a,r} (D.pointMeasure e))

variable (π : L.Irr.{g,max (a+1) r})

theorem atGroup_computes : (D.atGroup e hc).Computes π :=
  (D.change e hc).computes _ π (D.computes (D.pointMeasure e) _)

theorem atGroup_rank :
    (D.atGroup e hc).rank π = GroupScheme.rationalCharacterRank
      (GroupScheme.Standard.leviScheme D.i D.ν (rootSet D.i D.ν
        ((D.system.{a,r} (D.pointMeasure e)).support ((D.change e hc).label π)))) :=
  D.rank_eq (D.pointMeasure e) _

/-- Exact class on the literal pullback of the packet representative. -/
def pointClass := ofRepresentation (SmoothRep.pullback e (L.model π))
  (hasFiniteLength_of_isIrreducible ((isIrreducible_comp_continuousMulEquiv_iff
    (L.model π).representation e).mpr π.val.exists_eq.choose_spec.choose))

private theorem pointClass_eq : D.pointClass e π = ofRepresentation
    ((D.group (D.pointMeasure e)).model ((D.change e hc).label π))
    (ConnectedSystem.length ((D.change e hc).label π)) := by
  obtain ⟨i⟩ := (D.change e hc).model_label π
  exact ofRepresentation_eq_of_equiv _ _ (equivOfIso i.symm)

/-- The canonical unadjusted operator, before converting either sign. -/
theorem atGroup_class :
    canonicalRationalAlternatingOperator.{a,r} D.reductive D.i D.ν D.maximal D.generic
        Aubert.General.dynamicInductionFiniteLength Aubert.General.dynamicJacquetFiniteLength
        (D.pointClass e π) =
      (-1 : ℤ) ^ ((D.system.{a,r} (D.pointMeasure e)).support ((D.change e hc).label π)).card •
        D.pointClass e ((D.atGroup e hc).dual π) := by
  rw [D.pointClass_eq e hc π, D.pointClass_eq e hc ((D.atGroup e hc).dual π), atGroup,
    Change.label_dual]
  exact D.canonical_class (D.pointMeasure e) _

/-- After the split-rank adjustment the sign is the split-center sign of the
cuspidal support Levi. Both classes use the actual packet representatives. -/
theorem atGroup_signed_class :
    (-1 : ℤ) ^ GroupScheme.splitTorusRank D.T •
      canonicalRationalAlternatingOperator.{a,r} D.reductive D.i D.ν D.maximal D.generic
        Aubert.General.dynamicInductionFiniteLength Aubert.General.dynamicJacquetFiniteLength
        (D.pointClass e π) =
      (-1 : ℤ) ^ (D.atGroup e hc).rank π •
        D.pointClass e ((D.atGroup e hc).dual π) := by
  rw [D.atGroup_class e hc π, smul_smul, ← pow_add]
  let I := (D.system.{a,r} (D.pointMeasure e)).support ((D.change e hc).label π)
  have hI := Finset.card_le_univ I
  have hr : Fintype.card D.Roots ≤ GroupScheme.splitTorusRank D.T := by
    have h := (GroupScheme.standardLeviCentralDirections.1 k D.G D.reductive D.T D.i D.maximal
      D.ν D.generic (GroupScheme.simpleRelativeRoots D.i D.ν) (Set.Subset.refl _)).2.2.2.2
    change _ + Nat.card D.Roots = _ at h
    rw [Nat.card_eq_fintype_card] at h
    omega
  have hrank : (D.atGroup e hc).rank π = ConnectedSystem.exponent D.centerRank I := rfl
  have hp : (-1 : ℤ) ^ (GroupScheme.splitTorusRank D.T + I.card) =
      (-1 : ℤ) ^ (D.atGroup e hc).rank π := by
    rw [hrank, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (ConnectedSystem.exponent _ _)]
    unfold ConnectedSystem.exponent centerRank
    congr 1
    omega
  rw [hp]

end LocalGroup.RationalChart

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,max (a+1) r,o} K)

/-- Geometric data on every connected group and smooth models for the full
orthogonal groups. No virtual identity is required on the connected groups. -/
structure Operators (k : Type a) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] where
  chart : ∀ H, B.C.kind H ≠ .evenO → LocalGroup.RationalChart k
  equiv : ∀ H h, (chart H h).X ≃ₜ* (B.Y.group H).X
  full : ∀ H, B.C.kind H = .evenO → LocalGroup.AubertModels.{g,max (a+1) r} (B.Y.group H)

namespace Operators
variable {B} (T : B.Operators k)

def models : B.Models := fun H => if h : B.C.kind H = .evenO then T.full H h
  else (T.chart H h).atGroup (T.equiv H h) (B.Y.connected H h)

theorem computes (ht : ∀ H h π, (T.full H h).Computes π) (H) (π) :
    (T.models H).Computes π := by
  unfold models
  split
  · exact ht _ _ _
  · exact LocalGroup.RationalChart.atGroup_computes _ _ _ _

/-- The only remaining component comparisons are on the full orthogonal groups. -/
theorem virtual {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,max (a+1) r,o,l} n)
    (hJ : U.J = B.duality T.models) (ht : ∀ H h π, (T.full H h).Computes π) : U.Virtual :=
  U.virtual_of_models T.models hJ fun _ _ _ _ => T.computes ht _ _

end Operators
end PacketTable
end Langlands.Endoscopy.Classification
