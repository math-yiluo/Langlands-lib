import Langlands.Covering.KazhdanPatterson.KPComparisonNonIntegerBranch
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProductInputStatements

/-! # Comparing two positive reducibility points on a Kazhdan–Patterson cuspidal line -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

/-- For an irreducible quasicuspidal genuine representation `ρ` of a Kazhdan–Patterson cover, the
ratio of two positive reducibility points is not an integer `k + 1` with `k ≥ 1`: `s` and
`s (k + 1)` are not both positive reducibility points of `ρ`. This is the integer case of the proof
of Lapid and Mínguez, Appendix A, Lemma A.3, for Kazhdan–Patterson covers. -/
def KPIntegerRatioIrreducibilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    ∀ (D : ∀ s, LocalSplitData (projection
        ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (r : ℕ) (h : 0 < r)
      (ρ : KPFamilyRep (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c ε D r),
    (letI := (D r).topology; ρ.obj.IsIrreducible) →
    (letI := (D r).topology; IsKPQuasicuspidal
      ((steinbergKPCocycle (hc r) (ψ r) n hn hA H 0).pointwiseMul (determinantTwist H c)) (D r) hn
      ρ.obj.representation) →
    ∀ (s : ℝ) (k : ℕ), 0 < k →
      IsKPPositiveReducibilityPoint H hn hA c hc ψ ε D h ρ s →
      IsKPPositiveReducibilityPoint H hn hA c hc ψ ε D h ρ (s * ((k : ℝ) + 1)) → False

section Comparison

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "GG" => fun s =>
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)

include hH hψ in
/-- **Two positive reducibility points coincide, given the integer case.** Let `ρ` be an
irreducible quasicuspidal genuine representation of the Kazhdan–Patterson cover of rank `r > 0`.
Suppose that for no positive integer `k` both `s` and `s (k + 1)` are positive reducibility points
of `ρ`. Then any two positive reducibility points of `ρ` are equal. -/
theorem eq_of_isKPPositiveReducibilityPoint {r : ℕ} (h : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal ((GG) r) (D r) hn ρ.obj.representation)
    (hint : ∀ (s : ℝ) (k : ℕ), 0 < k →
      IsKPPositiveReducibilityPoint H hn hA c hc ψ ε D h ρ s →
      IsKPPositiveReducibilityPoint H hn hA c hc ψ ε D h ρ (s * ((k : ℝ) + 1)) → False)
    {s s' : ℝ} (hpt : IsKPPositiveReducibilityPoint H hn hA c hc ψ ε D h ρ s)
    (hpt' : IsKPPositiveReducibilityPoint H hn hA c hc ψ ε D h ρ s') : s = s' := by
  have key : ∀ {s s' : ℝ}, IsKPPositiveReducibilityPoint H hn hA c hc ψ ε D h ρ s →
      IsKPPositiveReducibilityPoint H hn hA c hc ψ ε D h ρ s' → s < s' → False := by
    intro s s' hp hp' hlt
    have hs : 0 < s := hp.1
    have ha : 1 < s' / s := (one_lt_div hs).mpr hlt
    obtain ⟨k, hk, hka, hak⟩ := exists_reducibilityComparison_interval ha
    have hs' : s * (s' / s) = s' := mul_div_cancel₀ s' hs.ne'
    rcases hak.lt_or_eq with hlt' | heq
    · exact false_of_nonInteger_reducibility_ratio hζ H hH hn hA c hc ψ hψ ε D h ρ hirr hq hk hka
        hlt' hp (by rw [hs']; exact hp')
    · exact hint s k hk hp (by rw [← heq, hs']; exact hp')
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · exact (key hpt hpt' hlt).elim
  · exact heq
  · exact (key hpt' hpt hgt).elim

end Comparison

/-- **Uniqueness of the positive reducibility point from the integer case.** The integer case
`KPIntegerRatioIrreducibilityStatement` implies `KPCuspidalReducibilityPointUniquenessStatement`;
the non-integer case is `false_of_nonInteger_reducibility_ratio`. -/
theorem kpCuspidalReducibilityPointUniqueness_of_integerRatio
    (hint : KPIntegerRatioIrreducibilityStatement.{u}) :
    KPCuspidalReducibilityPointUniquenessStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r h ρ hirr hq B s s' hs hs' m m' ω ω' τ τ'
    hτ hτ' hred hred'
  exact eq_of_isKPPositiveReducibilityPoint hζ H hH hn hA c hc ψ hψ ε D h ρ hirr hq
    (hint F n hζ hn hA H hH c hc ψ hψ D ε r h ρ hirr hq) ⟨hs, m, ω, τ, hτ, hred⟩
    ⟨hs', m', ω', τ', hτ', hred'⟩

end Langlands.KazhdanPatterson
