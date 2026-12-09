import Langlands.Representation.Classification.SpehIsomorphismAdapters
import Langlands.Representation.NormalizedIntertwining.SpehBlockHolomorphy
import Langlands.Representation.NormalizedIntertwining.SpehBlockImage
import Langlands.Representation.NormalizedIntertwining.SpehBlockNormalization

/-! Centered segment coordinates for the Speh-block holomorphy statement. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear HarmonicAnalysis

universe uF uV

set_option maxHeartbeats 1500000 in
/-- The arbitrary shape and the isomorphic representatives in the Speh-block
statement can be expressed in the centered segment coordinates. -/
theorem spehBlockHolomorphy_of_centeredSegments
    (hcenter : ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
      (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
      (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
      (m : ℕ) (n k : Fin m → ℕ)
      (δ : letI := F.canonicalTopologicalData.topology
        ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
      (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData (segmentBlockShape n k)),
      (∀ i, (centeredSegmentDatum n k F δ i).IsSpeh (J i)) →
      ∀ t : Fin m → ℂ, (∀ i j : Fin m, i < j → -1 < (t i - t j).re) →
      ∀ σ : Equiv.Perm (Fin m),
        IsNormalizedHolomorphicAt F ψ ν σ J t ∧
          ∀ A, IsNormalizedValue F ψ ν σ J t A → A ≠ 0) :
    SpehBlockHolomorphyStatement.{uF, uV} := by
  intro p _ F ψ ν N B
  obtain ⟨m, b, hb, hsum⟩ := B
  intro J hJ t ht σ
  let := F.canonicalTopologicalData.topology
  let V (r : ℕ) := SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier)
  have hdata (i : Fin m) :
      ∃ (n k : ℕ) (δ : V (n + 1)) (S : V ((k + 1) * (n + 1)))
        (h : (k + 1) * (n + 1) = b i),
        (centeredSegmentDatum (fun _ : Fin 1 => n) (fun _ => k) F (fun _ => δ) 0).IsSpeh S ∧
          Nonempty ((Eq.ndrec (motive := V) S h) ≅ J i) := by
    obtain ⟨⟨r, hr, l, hl, δ⟩, S, h, hS, hSIso⟩ := hJ i
    cases r with
    | zero => exact (Nat.not_lt_zero _ hr).elim
    | succ n =>
      cases l with
      | zero => exact (Nat.not_lt_zero _ hl).elim
      | succ k => exact ⟨n, k, δ, S, h, hS, hSIso⟩
  choose n k δ S hsize hS hSIso using hdata
  have he : b = fun i => (k i + 1) * (n i + 1) := funext fun i => (hsize i).symm
  subst b
  subst N
  refine hcenter p F ψ ν m n k δ J (fun i => ?_) t ht σ
  obtain ⟨e⟩ := hSIso i
  exact Classification.SpehDatum.IsSpeh.of_iso _ (hS i) e

variable {p m : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {n k : Fin m → ℕ}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  (δ : letI := F.canonicalTopologicalData.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  {J : Blocks.{uF, max uF uV} F.canonicalTopologicalData (segmentBlockShape n k)}

set_option maxHeartbeats 1500000 in
/-- The Speh relation supplies exactly the local image hypothesis of the
square-integrable segment diagram. -/
theorem centeredSegmentDatum_exists_normalizedImage
    (hImage : LanglandsQuotientImageStatement.{uF, uV})
    (hJ : ∀ i, (centeredSegmentDatum n k F δ i).IsSpeh (J i)) (i : Fin m) :
    ∃ A, IsNormalizedValue F ψ ν
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => δ i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv (J i).representation) := by
  let d := centeredSegmentDatum n k F δ i
  let θ : Fin (k i + 1) → ℂ := fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)
  have hθ : (fun j => (d.exponent j : ℂ)) = θ :=
    funext fun j => congrArg Complex.ofReal (centeredSegmentDatum_exponent n k F δ i j)
  change ∃ A, IsNormalizedValue F ψ ν
      (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos) Fin.revPerm (fun _ => δ i) θ A ∧
    letI := F.canonicalTopologicalData.topology
    Nonempty (A.range.toRepresentation.Equiv (J i).representation)
  rw [← hθ]
  exact exists_normalizedValue_range_equiv_speh hImage ψ ν d (J i) (hJ i)

end Langlands.NormalizedIntertwining
