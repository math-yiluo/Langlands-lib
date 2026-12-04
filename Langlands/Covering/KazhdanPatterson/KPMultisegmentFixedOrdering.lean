import Langlands.Covering.KazhdanPatterson.KPMultisegmentCoarseCompatibility
import Langlands.Covering.KazhdanPatterson.KPSegmentConstituentWeakEquivalence

/-! # Independence of the inducing data for a fixed multisegment enumeration -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

omit [NeZero n] in
/-- An enumeration of positive degree is nonempty. -/
theorem KPMultisegmentOrdering.length_pos_of_degree_pos (hr : 0 < r)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) : 0 < d.length := by
  refine Nat.pos_of_ne_zero fun h0 => hr.ne' ?_
  have hsum : ∑ i, (d.segments i).val.degree = 0 :=
    Finset.sum_eq_zero fun i _ => (Nat.not_lt_zero i.val (h0 ▸ i.isLt)).elim
  exact d.degree_sum.symm.trans hsum

/-- In positive degree, two realizations of the ordered product of the representations
`Z(Δᵢ)` along the same enumeration and at the same central character are isomorphic. -/
theorem KPMultisegmentOrdering.IsSocleProduct.nonempty_iso
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
        torusPairing H c t v) (hr : 0 < r)
    {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    {ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {P P' : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε}
    (hP : d.IsSocleProduct ω P) (hP' : d.IsSocleProduct ω P') :
    letI := (D r).topology
    Nonempty (P ≅ P') := by
  let : TopologicalSpace ((K r).pointwiseMul (determinantTwist H c)).Extension := (D r).topology
  rcases hP with ⟨hd, Z, hZ, m, τ, hτ, ⟨j⟩⟩ | ⟨h0, -⟩
  · rcases hP' with ⟨_, Z', hZ', m', τ', hτ', ⟨j'⟩⟩ | ⟨h0, -⟩
    · have hweak : KPBlockwiseWeaklyEquivalent hn K H c D ε d.shape Z Z' := fun i => by
        obtain ⟨ωᵢ, hᵢ⟩ := hZ i
        obtain ⟨ωᵢ', hᵢ'⟩ := hZ' i
        exact KPCuspidalSegment.socle_weaklyEquivalent hskew hrad htorus (d.segments i) hᵢ hᵢ'
      have hirr (i : Fin d.shape.length) :
          letI := (D (d.shape.size i)).topology; (Z' i).obj.IsIrreducible := by
        obtain ⟨ωᵢ', hᵢ'⟩ := hZ' i
        exact KPCuspidalSegment.socle_isIrreducible (d.segments i) ωᵢ' (Z' i) hᵢ'
      obtain ⟨i⟩ := kpInduced_iso_of_weakBlockEquivalence hn hA K H c D ε d.shape hd hweak hirr
        hr hskew hrad htorus m m' ω τ τ' hτ hτ'
      exact ⟨j ≪≫ i ≪≫ j'.symm⟩
    · omega
  · have hsum : ∑ i, (d.segments i).val.degree = 0 :=
      Finset.sum_eq_zero fun i _ => (Nat.not_lt_zero i.val (h0 ▸ i.isLt)).elim
    exact (hr.ne' (d.degree_sum.symm.trans hsum)).elim

/-- In positive degree, two realizations of the ordered product of the representations
`L(Δᵢ)` along the same enumeration and at the same central character are isomorphic. -/
theorem KPMultisegmentOrdering.IsCosocleProduct.nonempty_iso
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
        torusPairing H c t v) (hr : 0 < r)
    {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    {ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {Q Q' : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε}
    (hQ : d.IsCosocleProduct ω Q) (hQ' : d.IsCosocleProduct ω Q') :
    letI := (D r).topology
    Nonempty (Q ≅ Q') := by
  let : TopologicalSpace ((K r).pointwiseMul (determinantTwist H c)).Extension := (D r).topology
  rcases hQ with ⟨hd, L, hL, m, τ, hτ, ⟨j⟩⟩ | ⟨h0, -⟩
  · rcases hQ' with ⟨_, L', hL', m', τ', hτ', ⟨j'⟩⟩ | ⟨h0, -⟩
    · have hweak : KPBlockwiseWeaklyEquivalent hn K H c D ε d.shape L L' := fun i => by
        obtain ⟨ωᵢ, hᵢ⟩ := hL i
        obtain ⟨ωᵢ', hᵢ'⟩ := hL' i
        exact KPCuspidalSegment.head_weaklyEquivalent hskew hrad htorus (d.segments i) hᵢ hᵢ'
      have hirr (i : Fin d.shape.length) :
          letI := (D (d.shape.size i)).topology; (L' i).obj.IsIrreducible := by
        obtain ⟨ωᵢ', hᵢ'⟩ := hL' i
        exact KPCuspidalSegment.head_isIrreducible (d.segments i) ωᵢ' (L' i) hᵢ'
      obtain ⟨i⟩ := kpInduced_iso_of_weakBlockEquivalence hn hA K H c D ε d.shape hd hweak hirr
        hr hskew hrad htorus m m' ω τ τ' hτ hτ'
      exact ⟨j ≪≫ i ≪≫ j'.symm⟩
    · omega
  · have hsum : ∑ i, (d.segments i).val.degree = 0 :=
      Finset.sum_eq_zero fun i _ => (Nat.not_lt_zero i.val (h0 ▸ i.isLt)).elim
    exact (hr.ne' (d.degree_sum.symm.trans hsum)).elim

end Langlands.KazhdanPatterson
