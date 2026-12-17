import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Endoscopy.Tempered.CosetRestrictionStatement
import Langlands.Representation.Compact.AdmissibleFiniteMultiplicityProof

/-! # Haar traces on the nonidentity component in a packet table -/

noncomputable section
namespace Langlands.Endoscopy.Outer
open Langlands.Endoscopy.Classification Packet Tempered
open MeasureTheory HarmonicAnalysis BaseChange

universe u v w i g r o

/-- The identity-component test, extended by zero and translated to the left coset. -/
abbrev outerTest (L : LocalGroup.{g}) (ε : L.X) :=
  cosetTest L.identity.toSubgroup L.identity.isOpen ε

/-- Twisted trace on the whole restriction, with the restricted Haar measure. -/
def cosetTrace (L : LocalGroup.{g}) (ε : L.X) (π : LocalGroup.Irr.{g,r} L) :
    Distribution L.identity.toSubgroup :=
  let H := L.identity.toSubgroup
  let ν := L.haar.comap ((↑) : H → L.X)
  letI : LocallyCompactSpace H := L.identity.isOpen.locallyCompactSpace
  haveI : ν.IsHaarMeasure := isHaarMeasure_comap_subtypeVal H L.identity.isOpen L.haar
  let ρ := (L.model π).representation
  have hρ : IsAdmissible (ρ.comp H.subtype) :=
    Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup (L.model π) π.property L.identity
  twistedDistribution ν (ρ.comp H.subtype) hρ (ρ ε)

/-- The coset chart parametrizes exactly the tests allowed by the outer
support condition, and has no extra index in the individual trace. -/
def CosetTraceStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (s : A (B.P x).I) (ε : (B.group x).X),
    B.C.kind (B.P x).group = .evenO → 0 < x.G.degree → s ∉ (B.P x).family.plus →
    ε ∉ (B.group x).identity →
    (∀ f : B.S.Test (B.P x).group, B.S.Support (B.P x) s f ↔
      ∃! φ, outerTest (B.group x) ε φ = f) ∧
    ∀ (φ : SchwartzBruhat (B.group x).identity.toSubgroup),
      B.S.Support (B.P x) s (outerTest (B.group x) ε φ) ∧
      ∀ π : LocalGroup.Irr.{g,r} (B.group x),
        B.S.theta (B.P x).group π (outerTest (B.group x) ε φ) = cosetTrace (B.group x) ε π φ

end Langlands.Endoscopy.Outer
