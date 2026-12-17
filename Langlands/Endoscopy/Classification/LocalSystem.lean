import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # A local packet assignment for the standard-degree induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Parameter

universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- The image in admissible irreducible classes is a subset of the tempered
ones, with a labeling by characters agreeing on all the original occurrences. -/
def TemperedSubset (x : Key K) : Prop :=
  (∀ c ∈ (B.packet x).Support, (B.group x).Tempered c) ∧
    Function.Bijective (B.packet x).toSupport ∧
      ∃ χ : (B.packet x).Support → AddChar (B.P x).family.Full ℂ,
        ∀ j, χ ((B.packet x).toSupport j) = (B.packet x).pairing j

/-- Transport of the old packet to a swapped presentation needs a comparison of
component quotients, in addition to the equation on parameter classes. -/
structure Swap (x : Key K) where
  φ : x.G.Param
  tempered : x.G.Tempered φ
  swapped : swapClass φ.val = x.ψ.val
  quotient : (B.P x).family.Full ≃+ (B.P ⟨x.G, x.field_eq, φ⟩).family.Full

namespace Swap
variable {B} {x : Key K} (d : B.Swap x)

abbrev original : Key K := ⟨x.G, x.field_eq, d.φ⟩

/-- The input for the old packet in an Aubert comparison. The label is
transported by equality of the groups and the character by pullback. -/
def old : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x) where
  Occ := (B.packet d.original).Occ
  label j := (show (B.P d.original).group = (B.P x).group from
    B.unique ((B.group_eq d.original).trans (B.group_eq x).symm)) ▸ (B.packet d.original).label j
  pairing j := ((B.packet d.original).pairing j).compAddMonoidHom d.quotient.toAddMonoidHom

end Swap
end PacketTable

/-- External comparisons are indexed by groups and are kept separate even
where they concern the same standard degree. -/
structure Comparisons (W : Type u) [Group W] [TopologicalSpace W] where
  restricted : Index (Quadratic W) → Prop
  late : Index (Quadratic W) → Prop
  spectral : Index (Quadratic W) → Prop

/-- One set of local inputs. The presentations are required to describe
the given parameters also at keys reached via endoscopic factors. -/
structure LocalSystem (W : Type u) [Group W] [TopologicalSpace W] where
  table : ∀ K : Option (Quadratic W), PacketTable.{u,v,w,i,g,r,o} K
  presents : ∀ K x, (table K).Presents x
  transfer : ∀ K, PacketTable.Transfers.{u,v,w,i,g,r,o,a} (table K)
  ops : ∀ K, (transfer K).Operators

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W)

/-- The thirteen predicates of the induction for this single assignment. -/
def claims : Claims W where
  paired G ψ := (L.table G.extension).Paired (G.key ψ)
  ecr1 G ψ := (L.transfer G.extension).ECR1 (G.key ψ)
  ecr2 G ψ := (L.transfer G.extension).ECR2 (G.key ψ)
  alir G ψ := (L.ops G.extension).ALIR (G.key ψ)
  multiplicityFree G ψ := ((L.table G.extension).packet (G.key ψ)).MultiplicityFree
  temperedMembers G ψ := (L.table G.extension).TemperedMembers (G.key ψ)
  scalarLIR G ψ := (L.ops G.extension).Scalar (G.key ψ)
  inductionFree G ψ := (L.ops G.extension).InductionFree (G.key ψ)
  disjoint G ψ := (L.ops G.extension).Disjoint (G.key ψ)
  unitary G ψ := (L.table G.extension).UnitaryMembers (G.key ψ)
  restrictedComparison := C.restricted
  unitarityInput := C.late
  spectral := C.spectral

/-- Direct character input, spelling out both relations including all full
representatives. It is independent of `Comparisons`. -/
def Character (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  let B := L.table G.extension
  let D := L.transfer G.extension
  let x := G.key ψ
  B.Paired x ∧ ECR.ECR1Statement (B.packet x) (D.L x) ∧
    ∀ s, ECR.ECR2Statement (B.packet x) (D.E x s)

def Relations (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  L.Character G ψ ∧ (L.ops G.extension).ALIR (G.key ψ)

/-- The two ranges of Hypothesis 1.10.4 for the specified assignment. -/
def PacketInput (G : Index (Quadratic W)) : Prop :=
  (∀ ψ, G.Tempered ψ → L.Relations G ψ) ∧
  ∀ H : Index (Quadratic W), H.degree < G.degree → ∀ ψ, L.Relations H ψ

/-- Hypothesis 5.1.1 in subset form, with no intertwining assertion. -/
def TemperedInput (G : Index (Quadratic W)) : Prop :=
  ∀ H : Index (Quadratic W), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
    L.Character H φ ∧ (L.table H.extension).TemperedSubset (H.key φ)

/-- Only the first two steps at the current degree. -/
structure Early (G : Index (Quadratic W)) : Prop where
  restricted : ∀ H : Index (Quadratic W), H.degree = G.degree →
    (L.claims C).Below H → C.restricted H
  tempered : ∀ H : Index (Quadratic W), H.degree = G.degree →
    (L.claims C).Below H → C.restricted H → ∀ φ, H.Tempered φ →
      L.Relations H φ ∧ ((L.table H.extension).packet (H.key φ)).MultiplicityFree ∧
        (L.table H.extension).TemperedMembers (H.key φ)

end LocalSystem
end Langlands.Endoscopy.Classification
