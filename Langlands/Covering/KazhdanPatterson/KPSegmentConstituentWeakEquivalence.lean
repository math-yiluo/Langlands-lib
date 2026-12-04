import Langlands.Covering.KazhdanPatterson.KPInducedProductWeakEquivalence
import Langlands.Covering.KazhdanPatterson.KPSegmentInductionDuality
import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.Representation.Classification.ConstituentCompatibilityAlgebraicProof
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.Representation.Classification.SegmentSocleDecreasingHead

/-! # Weak equivalence of segment constituents at different central characters -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- If `P` and `P'` are weakly equivalent, then the irreducible socle of `P` is weakly
equivalent to the irreducible socle of `P'`. -/
theorem kpWeaklyEquivalent_of_isIrreducibleSocle {r : ℕ}
    {P P' Z Z' : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε}
    (h : letI := (D r).topology
      IsKPWeaklyEquivalent (inl ((K r).pointwiseMul (determinantTwist H c)))
        (projection ((K r).pointwiseMul (determinantTwist H c))) (D r).continuous_projection
        (projection_inl ((K r).pointwiseMul (determinantTwist H c))) n hn ε P P')
    (hZ : letI := (D r).topology; IsIrreducibleSocle P.obj.representation Z.obj.representation)
    (hZ' : letI := (D r).topology;
      IsIrreducibleSocle P'.obj.representation Z'.obj.representation) :
    letI := (D r).topology
    IsKPWeaklyEquivalent (inl ((K r).pointwiseMul (determinantTwist H c)))
      (projection ((K r).pointwiseMul (determinantTwist H c))) (D r).continuous_projection
      (projection_inl ((K r).pointwiseMul (determinantTwist H c))) n hn ε Z Z' := by
  let : TopologicalSpace ((K r).pointwiseMul (determinantTwist H c)).Extension := (D r).topology
  obtain ⟨χ, hχ, ⟨i⟩⟩ := h
  let e := SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso i)
  have ht := (Classification.isIrreducibleSocle_twist_iff
    (kpDeterminantCharacter (projection ((K r).pointwiseMul (determinantTwist H c))) χ)
    P.obj.representation Z.obj.representation).mpr hZ
  obtain ⟨hZirr, j, hj, -⟩ := ht.of_equiv e
  obtain ⟨q⟩ := hZ'.nonempty_equiv_of_subrepresentation hZirr j hj
  exact ⟨χ, hχ, ⟨ObjectProperty.isoMk _ (SmoothRep.mkIso q)⟩⟩

/-- If `P` and `P'` are weakly equivalent, then the irreducible head of `P` is weakly
equivalent to the irreducible head of `P'`. -/
theorem kpWeaklyEquivalent_of_isIrreducibleHead {r : ℕ}
    {P P' L L' : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε}
    (h : letI := (D r).topology
      IsKPWeaklyEquivalent (inl ((K r).pointwiseMul (determinantTwist H c)))
        (projection ((K r).pointwiseMul (determinantTwist H c))) (D r).continuous_projection
        (projection_inl ((K r).pointwiseMul (determinantTwist H c))) n hn ε P P')
    (hL : letI := (D r).topology; IsIrreducibleHead P.obj.representation L.obj.representation)
    (hL' : letI := (D r).topology;
      IsIrreducibleHead P'.obj.representation L'.obj.representation) :
    letI := (D r).topology
    IsKPWeaklyEquivalent (inl ((K r).pointwiseMul (determinantTwist H c)))
      (projection ((K r).pointwiseMul (determinantTwist H c))) (D r).continuous_projection
      (projection_inl ((K r).pointwiseMul (determinantTwist H c))) n hn ε L L' := by
  let : TopologicalSpace ((K r).pointwiseMul (determinantTwist H c)).Extension := (D r).topology
  obtain ⟨χ, hχ, ⟨i⟩⟩ := h
  let e := SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso i)
  have ht := (Classification.isIrreducibleHead_twist_iff
    (kpDeterminantCharacter (projection ((K r).pointwiseMul (determinantTwist H c))) χ)
    P.obj.representation L.obj.representation).mpr hL
  obtain ⟨hLirr, q, hq, -⟩ := ht.of_equiv e
  obtain ⟨f⟩ := hL'.nonempty_equiv_of_quotient hLirr q hq
  exact ⟨χ, hχ, ⟨ObjectProperty.isoMk _ (SmoothRep.mkIso f)⟩⟩

variable [NeZero n] {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}

/-- For a segment with an irreducible base, any two representations `Z(Δ)_ω` and
`Z(Δ)_ω'`, for possibly different central characters, are weakly equivalent. -/
theorem KPSegment.socle_weaklyEquivalent
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
        torusPairing H c t v)
    {ω ω' : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Z Z' : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z)
    (hZ' : IsKPSegmentSocle hn hA K H c D ε Δ ω' Z') :
    letI := (D Δ.degree).topology
    IsKPWeaklyEquivalent (inl ((K Δ.degree).pointwiseMul (determinantTwist H c)))
      (projection ((K Δ.degree).pointwiseMul (determinantTwist H c)))
      (D Δ.degree).continuous_projection
      (projection_inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) n hn ε Z Z' := by
  obtain ⟨m, τ, hτ, hsoc⟩ := hZ
  obtain ⟨m', τ', hτ', hsoc'⟩ := hZ'
  have hirr (i : Fin Δ.shape.length) :
      letI := (D (Δ.shape.size i)).topology; (Δ.factors i).obj.IsIrreducible :=
    Δ.member_isIrreducible i hbase
  have hweak : KPBlockwiseWeaklyEquivalent hn K H c D ε Δ.shape Δ.factors Δ.factors :=
    fun i => by
      let := (D (Δ.shape.size i)).topology
      exact isKPWeaklyEquivalent_of_iso _ _ _ _ _ _ _ (Iso.refl _)
  exact kpWeaklyEquivalent_of_isIrreducibleSocle
    (kpInduced_weaklyEquivalent_of_weakBlockEquivalence hn hA K H c D ε Δ.shape Δ.length_pos
      hweak hirr Δ.degree_pos hskew hrad htorus m m' ω ω' τ τ' hτ hτ') hsoc hsoc'

/-- For a segment with an irreducible base, any two representations `L(Δ)_ω` and
`L(Δ)_ω'`, for possibly different central characters, are weakly equivalent. -/
theorem KPSegment.head_weaklyEquivalent
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
        torusPairing H c t v)
    {ω ω' : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {L L' : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε}
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L)
    (hL' : IsKPSegmentHead hn hA K H c D ε Δ ω' L') :
    letI := (D Δ.degree).topology
    IsKPWeaklyEquivalent (inl ((K Δ.degree).pointwiseMul (determinantTwist H c)))
      (projection ((K Δ.degree).pointwiseMul (determinantTwist H c)))
      (D Δ.degree).continuous_projection
      (projection_inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) n hn ε L L' := by
  obtain ⟨m, τ, hτ, hhead⟩ := hL
  obtain ⟨m', τ', hτ', hhead'⟩ := hL'
  have hirr (i : Fin Δ.shape.length) :
      letI := (D (Δ.shape.size i)).topology; (Δ.factors i).obj.IsIrreducible :=
    Δ.member_isIrreducible i hbase
  have hweak : KPBlockwiseWeaklyEquivalent hn K H c D ε Δ.shape Δ.factors Δ.factors :=
    fun i => by
      let := (D (Δ.shape.size i)).topology
      exact isKPWeaklyEquivalent_of_iso _ _ _ _ _ _ _ (Iso.refl _)
  exact kpWeaklyEquivalent_of_isIrreducibleHead
    (kpInduced_weaklyEquivalent_of_weakBlockEquivalence hn hA K H c D ε Δ.shape Δ.length_pos
      hweak hirr Δ.degree_pos hskew hrad htorus m m' ω ω' τ τ' hτ hτ') hhead hhead'

/-- For a cuspidal segment, any two representations `Z(Δ)_ω` and `Z(Δ)_ω'` are weakly
equivalent. -/
theorem KPCuspidalSegment.socle_weaklyEquivalent
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
        torusPairing H c t v)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω ω' : Subgroup.center
      ((K Δ.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Z Z' : KPGenuineSmoothRep.{u, u} ((K Δ.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ.val.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z)
    (hZ' : IsKPSegmentSocle hn hA K H c D ε Δ.val ω' Z') :
    letI := (D Δ.val.degree).topology
    IsKPWeaklyEquivalent (inl ((K Δ.val.degree).pointwiseMul (determinantTwist H c)))
      (projection ((K Δ.val.degree).pointwiseMul (determinantTwist H c)))
      (D Δ.val.degree).continuous_projection
      (projection_inl ((K Δ.val.degree).pointwiseMul (determinantTwist H c))) n hn ε Z Z' := by
  obtain ⟨Δ₀, hΔ₀⟩ := Δ
  exact Δ₀.socle_weaklyEquivalent hΔ₀.1.1 hskew hrad htorus hZ hZ'

/-- For a cuspidal segment, any two representations `L(Δ)_ω` and `L(Δ)_ω'` are weakly
equivalent. -/
theorem KPCuspidalSegment.head_weaklyEquivalent
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
        torusPairing H c t v)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω ω' : Subgroup.center
      ((K Δ.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {L L' : KPGenuineSmoothRep.{u, u} ((K Δ.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ.val.degree).topology ε}
    (hL : IsKPSegmentHead hn hA K H c D ε Δ.val ω L)
    (hL' : IsKPSegmentHead hn hA K H c D ε Δ.val ω' L') :
    letI := (D Δ.val.degree).topology
    IsKPWeaklyEquivalent (inl ((K Δ.val.degree).pointwiseMul (determinantTwist H c)))
      (projection ((K Δ.val.degree).pointwiseMul (determinantTwist H c)))
      (D Δ.val.degree).continuous_projection
      (projection_inl ((K Δ.val.degree).pointwiseMul (determinantTwist H c))) n hn ε L L' := by
  obtain ⟨Δ₀, hΔ₀⟩ := Δ
  exact Δ₀.head_weaklyEquivalent hΔ₀.1.1 hskew hrad htorus hL hL'

/-- `X` is a representation `Z(Δ)_ω` of the cuspidal segment `Δ` for some central character
`ω` (Kaplan, Lapid and Zou, Proposition 7.2). -/
def KPCuspidalSegment.IsSocleRepresentation (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (X : KPGenuineSmoothRep.{u, u} ((K Δ.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ.val.degree).topology ε) : Prop :=
  ∃ ω : Subgroup.center ((K Δ.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ,
    IsKPSegmentSocle hn hA K H c D ε Δ.val ω X

/-- `X` is a representation `L(Δ)_ω` of the cuspidal segment `Δ` for some central character
`ω` (Kaplan, Lapid and Zou, Proposition 7.2). -/
def KPCuspidalSegment.IsHeadRepresentation (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (X : KPGenuineSmoothRep.{u, u} ((K Δ.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ.val.degree).topology ε) : Prop :=
  ∃ ω : Subgroup.center ((K Δ.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ,
    IsKPSegmentHead hn hA K H c D ε Δ.val ω X

/-- Any two representations `Z(Δ)_ω` and `Z(Δ)_ω'` of a cuspidal segment are weakly
equivalent: the weak class of `Z(Δ)_ω` does not depend on `ω`. -/
theorem KPCuspidalSegment.IsSocleRepresentation.weaklyEquivalent
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
        torusPairing H c t v)
    {Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    {X Y : KPGenuineSmoothRep.{u, u} ((K Δ.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ.val.degree).topology ε}
    (hX : Δ.IsSocleRepresentation X) (hY : Δ.IsSocleRepresentation Y) :
    letI := (D Δ.val.degree).topology
    IsKPWeaklyEquivalent (inl ((K Δ.val.degree).pointwiseMul (determinantTwist H c)))
      (projection ((K Δ.val.degree).pointwiseMul (determinantTwist H c)))
      (D Δ.val.degree).continuous_projection
      (projection_inl ((K Δ.val.degree).pointwiseMul (determinantTwist H c))) n hn ε X Y := by
  obtain ⟨ω, hω⟩ := hX
  obtain ⟨ω', hω'⟩ := hY
  exact KPCuspidalSegment.socle_weaklyEquivalent hskew hrad htorus Δ hω hω'

/-- Any two representations `L(Δ)_ω` and `L(Δ)_ω'` of a cuspidal segment are weakly
equivalent: the weak class of `L(Δ)_ω` does not depend on `ω`. -/
theorem KPCuspidalSegment.IsHeadRepresentation.weaklyEquivalent
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
        torusPairing H c t v)
    {Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    {X Y : KPGenuineSmoothRep.{u, u} ((K Δ.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ.val.degree).topology ε}
    (hX : Δ.IsHeadRepresentation X) (hY : Δ.IsHeadRepresentation Y) :
    letI := (D Δ.val.degree).topology
    IsKPWeaklyEquivalent (inl ((K Δ.val.degree).pointwiseMul (determinantTwist H c)))
      (projection ((K Δ.val.degree).pointwiseMul (determinantTwist H c)))
      (D Δ.val.degree).continuous_projection
      (projection_inl ((K Δ.val.degree).pointwiseMul (determinantTwist H c))) n hn ε X Y := by
  obtain ⟨ω, hω⟩ := hX
  obtain ⟨ω', hω'⟩ := hY
  exact KPCuspidalSegment.head_weaklyEquivalent hskew hrad htorus Δ hω hω'

end Langlands.KazhdanPatterson
