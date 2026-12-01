import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleDerivativeStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleTopDerivativeVanishingProof
import Langlands.AllFieldBZ.Representation.Classification.DivisibleBlockSegmentJacquetProof
import Langlands.AllFieldBZ.Representation.Classification.SingletonSegmentSocle
import Langlands.AllFieldBZ.Representation.Classification.SupercuspidalDerivativesProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.UniformJacquetVanishingProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalTensorProof
import Langlands.AllFieldBZ.Representation.Derivative.TwoBlockDerivativeComparison
import Langlands.AllFieldBZ.Representation.Derivative.OrderedCuspidalProductNondegeneracyProof

/-! The derivative of a segment socle from its last Jacquet factor. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData
open Langlands.AllFieldBZ.Derivative
open SegmentSingleton (isSupercuspidal_of_isSegmentSocle_length_one)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)
variable (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology)

private theorem segment_eq_of_base_length {Γ Δ : Segment.{uV,uF} T}
    (hb : Γ.base = Δ.base) (hl : Γ.length = Δ.length) : Γ = Δ := by
  cases Γ
  cases Δ
  cases hb
  cases hl
  rfl

private theorem isSegmentSocle_of_rankIso {Γ Ξ : Segment.{uV,uF} T}
    (hΓ : Γ = Ξ) {a : ℕ} (h : Γ.degree = a) (h' : a = Ξ.degree) :
    letI := T.topology
    ∀ (X Y : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier)),
      Nonempty (X ≅ Y) → T.IsSegmentSocle Γ (h.symm ▸ Y) →
        T.IsSegmentSocle Ξ ((generalLinearRankCast T h').obj X) := by
  subst Ξ
  subst a
  let := T.topology
  rintro X Y ⟨e⟩ ⟨A, hA, hY⟩
  exact ⟨A, hA, hY.of_targetEquiv (SmoothRep.equivOfIso e.symm)⟩

private theorem topOrder_finrank_singleton (Γ : Segment.{uV,uF} T)
    (hΓ : Γ.length = 1) :
    letI := T.topology
    ∀ X : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier),
      T.IsSegmentSocle Γ X →
        Module.finrank ℂ ((generalLinearDerivative T ψ Γ.degree Γ.degree le_rfl).obj X) = 1 := by
  let := T.topology
  intro X hX
  have hi : X.IsIrreducible := by
    obtain ⟨_, _, h⟩ := hX
    exact h.1
  have hc := isSupercuspidal_of_isSegmentSocle_length_one T Γ hΓ X hX
  have hdim (n : ℕ) (hn : 0 < n) :
      ∀ (A : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier)),
        A.IsIrreducible → IsSupercuspidal A.representation →
          Module.finrank ℂ ((generalLinearDerivative T ψ n n le_rfl).obj A) = 1 := by
    cases n with
    | zero => omega
    | succ m =>
      intro A hA hSc
      exact (supercuspidalDerivatives.{uF,max uF uV} F T ψ m A hA hSc).2
  exact hdim Γ.degree Γ.degree_pos X hi hc

private theorem topDerivative_subsingleton_of_cast {a b : ℕ} (e : a = b) :
    letI := T.topology
    ∀ X : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear b F.Carrier),
      Subsingleton ((generalLinearDerivative T ψ a a le_rfl).obj (e.symm ▸ X)) →
        Subsingleton ((topDerivative T ψ b).obj X) := by
  subst b
  let := T.topology
  intro X hX
  change Subsingleton ((generalLinearRankCast T (Nat.sub_self a)).obj
    ((generalLinearDerivative T ψ a a le_rfl).obj X))
  rw [← not_nontrivial_iff_subsingleton, RestrictionBridge.nontrivial_generalLinearRankCast_iff]
  exact not_nontrivial_iff_subsingleton.mpr hX

private theorem topDerivative_finrank_of_cast {a b : ℕ} (e : a = b) :
    letI := T.topology
    ∀ X : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear b F.Carrier),
      Module.finrank ℂ ((topDerivative T ψ b).obj X) =
        Module.finrank ℂ ((generalLinearDerivative T ψ a a le_rfl).obj (e.symm ▸ X)) := by
  subst b
  let := T.topology
  intro X
  change Module.finrank ℂ ((generalLinearRankCast T (Nat.sub_self a)).obj
    ((generalLinearDerivative T ψ a a le_rfl).obj X)) = _
  exact OrderedCuspidalProductNondegeneracy.finrank_generalLinearRankCast T (Nat.sub_self a) _

private theorem twoBlock_target_divisible {r a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b = n) (hA : r ∣ a) (hB : r ∣ b) :
    ∀ i, r ∣ (BlockShape.ofPair a b ha hb h).size i := by
  intro i
  change Fin 2 at i
  fin_cases i
  · exact hA
  · exact hB

private theorem proper_derivative_vanish
    (hTop : SegmentSocleTopDerivativeVanishingStatement.{uF,uV})
    (hJac : DivisibleBlockSegmentJacquetStatement.{uF,uV} F T)
    (Δ : Segment.{uV,uF} T) (k : ℕ) (hk0 : 0 < k) (hkN : k < Δ.degree)
    (hk : k ≤ Δ.degree) (hkne : k ≠ Δ.rank) :
    letI := T.topology
    ∀ π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier),
      T.IsSegmentSocle Δ π →
      Subsingleton ((generalLinearDerivative T ψ Δ.degree k hk).obj π) := by
  let := T.topology
  intro π hπ
  let a := Δ.degree - k
  have ha : 0 < a := Nat.sub_pos_of_lt hkN
  have hab : a + k = Δ.degree := Nat.sub_add_cancel hk
  let C := BlockShape.ofPair a k ha hk0 hab
  by_cases hdiv : Δ.rank ∣ k
  · have haDiv : Δ.rank ∣ a := Nat.dvd_sub (Nat.dvd_mul_left Δ.rank Δ.length) hdiv
    obtain ⟨Γ, hΓ, A, hA, ⟨e⟩⟩ :=
      (hJac Δ π C (twoBlock_target_divisible ha hk0 hab haDiv hdiv)).1 hπ
    obtain ⟨q, hq⟩ := hdiv
    have hlen : (Γ (1 : Fin 2)).length = q := by
      have he := (hA (1 : Fin 2)).1
      change (Γ (1 : Fin 2)).length = k / Δ.rank at he
      rwa [hq, Nat.mul_div_cancel_left _ Δ.rank_pos] at he
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp [hq] at hk0
    have hq1 : q ≠ 1 := by
      rintro rfl
      exact hkne (by simpa using hq)
    have hZ := (hA (1 : Fin 2)).2.2
    have hD := hTop F T ψ (Γ (1 : Fin 2)) _ (by omega) hZ
    exact subsingleton_derivative_of_twoBlockJacquet T ψ ha hk0 hab hk π A
      ⟨SmoothRep.mkIso e⟩ (topDerivative_subsingleton_of_cast T ψ (hΓ (1 : Fin 2)) _ hD)
  · obtain ⟨A, _, _, j, hj, _⟩ := hπ
    let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
    let τ := FiniteTensor.externalSmoothObject (fun i => (T.segmentFactor Δ A i).obj)
    have hQ := (CuspidalSupport.glCuspidalTensor.{uV,uF}
      F T Δ.degree Δ.degree_pos B (T.segmentFactor Δ A)).2.2
    have hsub : SmoothRep.IsSubquotient π ((T.normalizedParabolicInductionFunctor B).obj τ) :=
      SmoothRep.IsSubrepresentation.isSubquotient ⟨SmoothRep.ofHom j, hj⟩
    have hJ := CuspidalSupport.uniformJacquetVanishing.{uF,uV}
      F T Δ.degree Δ.rank B C (fun _ => rfl) (1 : Fin 2) hdiv τ hQ π hsub
    exact subsingleton_derivative_of_jacquet T ψ ha hk0 hab hk π hJ

private theorem derivative_at_cuspidal_rank
    (hJac : DivisibleBlockSegmentJacquetStatement.{uF,uV} F T)
    (Δ : Segment.{uV,uF} T) (hr : Δ.rank ≤ Δ.degree) (h₂ : 2 ≤ Δ.length)
    (hcast : Δ.degree - Δ.rank = (Δ.length - 1) * Δ.rank) :
    letI := T.topology
    ∀ π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier),
      T.IsSegmentSocle Δ π →
        T.IsSegmentSocle ⟨Δ.base, Δ.length - 1, by omega⟩
          ((generalLinearRankCast T hcast).obj
            ((generalLinearDerivative T ψ Δ.degree Δ.rank hr).obj π)) := by
  let := T.topology
  intro π hπ
  let a := Δ.degree - Δ.rank
  let b := Δ.rank
  have ha : 0 < a := by
    change 0 < Δ.degree - Δ.rank
    rw [hcast]
    exact Nat.mul_pos (by omega) Δ.rank_pos
  have hab : a + b = Δ.degree := Nat.sub_add_cancel hr
  let C := BlockShape.ofPair a b ha Δ.rank_pos hab
  have haDiv : Δ.rank ∣ a := by
    change Δ.rank ∣ Δ.degree - Δ.rank
    rw [hcast]
    exact Nat.dvd_mul_left Δ.rank _
  obtain ⟨Γ, hΓ, A, hA, ⟨e⟩⟩ :=
    (hJac Δ π C (twoBlock_target_divisible ha Δ.rank_pos hab haDiv (dvd_refl b))).1 hπ
  have hBlen : (Γ (1 : Fin 2)).length = 1 := by
    have he := (hA (1 : Fin 2)).1
    change (Γ (1 : Fin 2)).length = Δ.rank / Δ.rank at he
    simpa [Nat.div_self Δ.rank_pos] using he
  have hB := topOrder_finrank_singleton T ψ (Γ (1 : Fin 2)) hBlen _ (hA (1 : Fin 2)).2.2
  have hBline : Module.finrank ℂ ((topDerivative T ψ b).obj (A (1 : Fin 2))) = 1 :=
    (topDerivative_finrank_of_cast T ψ (hΓ (1 : Fin 2)) _).trans hB
  let X := (generalLinearDerivative T ψ Δ.degree Δ.rank hr).obj π
  obtain ⟨eX⟩ := derivative_iso_first_of_twoBlockJacquet T ψ ha Δ.rank_pos hab hr
    (rfl : Δ.degree - b = a) π A ⟨SmoothRep.mkIso e⟩ hBline
  have eX' : X ≅ A (0 : Fin 2) := eX
  have hFirstLen : (Γ (0 : Fin 2)).length = Δ.length - 1 := by
    have he := (hA (0 : Fin 2)).1
    change (Γ (0 : Fin 2)).length = (Δ.degree - Δ.rank) / Δ.rank at he
    rwa [hcast, Nat.mul_div_cancel _ Δ.rank_pos] at he
  have hFirstBase : (Γ (0 : Fin 2)).base = Δ.base := by
    have he := (hA (0 : Fin 2)).2.1
    change (Γ (0 : Fin 2)).base =
      Δ.member (∑ j : Fin 2 with j < 0, C.size j / Δ.rank) at he
    simpa [Fin.not_lt_zero] using he
  let Ξ : Segment.{uV,uF} T := ⟨Δ.base, Δ.length - 1, by omega⟩
  have hFirst : Γ (0 : Fin 2) = Ξ := segment_eq_of_base_length T hFirstBase hFirstLen
  exact isSegmentSocle_of_rankIso T hFirst (hΓ (0 : Fin 2)) hcast X (A (0 : Fin 2))
    ⟨eX'⟩ (hA (0 : Fin 2)).2.2

/-- The segment derivative formulas follow from the two-block Jacquet
calculation and top derivative vanishing for nonsingletons. -/
theorem segmentSocleDerivative_of_jacquet
    (hTop : SegmentSocleTopDerivativeVanishingStatement.{uF,uV})
    (hJac : ∀ (F : LocalFieldPackage.{uF}) (T : F.TopologicalData),
      DivisibleBlockSegmentJacquetStatement.{uF,uV} F T) :
    SegmentSocleDerivativeStatement.{uF,uV} := by
  intro F T
  let := T.topology
  intro ψ Δ π hπ
  refine ⟨?_, ?_, fun hr h₂ hcast =>
    derivative_at_cuspidal_rank T ψ (hJac F T) Δ hr h₂ hcast π hπ⟩
  · intro k hk hk0 hkne
    rcases lt_or_eq_of_le hk with hkN | rfl
    · exact proper_derivative_vanish T ψ hTop (hJac F T) Δ k hk0 hkN hk hkne π hπ
    · have h₂ : 2 ≤ Δ.length := by
        by_contra h
        have hlen : Δ.length = 1 := by have := Δ.length_pos; omega
        exact hkne (by simp [Segment.degree, hlen])
      exact hTop F T ψ Δ π h₂ hπ
  · intro hr h₁
    have he : Δ.rank = Δ.degree := by simp [Segment.degree, h₁]
    have horder (k : ℕ) (hk : k ≤ Δ.degree) (h : k = Δ.degree) :
        Module.finrank ℂ ((generalLinearDerivative T ψ Δ.degree k hk).obj π) =
          Module.finrank ℂ ((generalLinearDerivative T ψ Δ.degree Δ.degree le_rfl).obj π) := by
      subst k
      rfl
    rw [horder Δ.rank hr he]
    exact topOrder_finrank_singleton T ψ Δ h₁ π hπ

/-- Derivatives of the actual segment socle over a nonarchimedean local field
(Zelevinsky 1980, Theorem 3.5). -/
theorem segmentSocleDerivative : SegmentSocleDerivativeStatement.{uF,uV} :=
  segmentSocleDerivative_of_jacquet segmentSocleTopDerivativeVanishing
    divisibleBlockSegmentJacquet

end Langlands.AllFieldBZ.Classification
