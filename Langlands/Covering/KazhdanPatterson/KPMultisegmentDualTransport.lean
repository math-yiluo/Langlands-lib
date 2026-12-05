import Langlands.Covering.KazhdanPatterson.KPMultisegmentClassificationStatement
import Langlands.Covering.KazhdanPatterson.KPMultisegmentDualCompatibility
import Langlands.Representation.Classification.Segments

/-! # Transporting genuine constituents across permitted enumerations -/

noncomputable section

namespace Langlands.KazhdanPatterson.KPMultisegmentOrdering

open CategoryTheory Classification
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}
  {d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}

local notation "σ" => (fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

/-- The Zelevinsky constituent transfers to a compatible permitted enumeration
with the same support multiset, by the product independence clause. -/
theorem IsZelevinskySocle.of_sameSegments {ω : Subgroup.center (σ r).Extension →* ℂˣ}
    {X : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε}
    (hclass : KPMultisegmentClassificationAtRank hn hA K H c D ε r)
    (hd' : d'.IsPrecedenceOrdered) (hc' : d'.IsCompatible ω)
    (hs : d.multisegment.SameSegments d'.multisegment) (h : d.IsZelevinskySocle ω X) :
    d'.IsZelevinskySocle ω X := by
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  obtain ⟨_, _, hex, hind, _⟩ := hclass
  obtain ⟨hd, P, hP, hX⟩ := h
  obtain ⟨P', hP'⟩ := (hex d' ω hd' hc').1
  obtain ⟨e⟩ := (hind d d' ω hd hd' hs).1 P P' hP hP'
  exact ⟨hd', P', hP', IsIrreducibleSocle.of_equiv
    (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e)) hX⟩

/-- The Langlands constituent transfers to a compatible permitted enumeration
with the same support multiset, by the product independence clause. -/
theorem IsLanglandsHead.of_sameSegments {ω : Subgroup.center (σ r).Extension →* ℂˣ}
    {X : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε}
    (hclass : KPMultisegmentClassificationAtRank hn hA K H c D ε r)
    (hd' : d'.IsPrecedenceOrdered) (hc' : d'.IsCompatible ω)
    (hs : d.multisegment.SameSegments d'.multisegment) (h : d.IsLanglandsHead ω X) :
    d'.IsLanglandsHead ω X := by
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  obtain ⟨_, _, hex, hind, _⟩ := hclass
  obtain ⟨hd, P, hP, hX⟩ := h
  obtain ⟨P', hP'⟩ := (hex d' ω hd' hc').2
  obtain ⟨e⟩ := (hind d d' ω hd hd' hs).2 P P' hP hP'
  exact ⟨hd', P', hP', IsIrreducibleHead.of_equiv
    (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e)) hX⟩

end Langlands.KazhdanPatterson.KPMultisegmentOrdering
