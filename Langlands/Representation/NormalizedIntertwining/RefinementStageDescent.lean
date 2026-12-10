import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitDescent
import Langlands.Representation.NormalizedIntertwining.RefinementIntegralSquare
import Langlands.Representation.NormalizedIntertwining.RefinementStageShifts
import Langlands.Representation.NormalizedIntertwining.InversionCoordinateComparison

/-!
# Holomorphy from embeddings of the blocks into inner inductions

Refine every block of a shape `B` into consecutive blocks (`S`), let `ξ` be blocks of the
flattened shape and `v` a parameter of it, and let `f i : π i → Ind(ξ restricted to S i, v)`
be injective intertwining maps of the blocks of `π` into the inner normalized inductions.
Inducing in stages embeds `I(π, t)` into `I(ξ, u t)`, `u(t)_{(i, j)} = t_i + v_{(i, j)}`, and the
standard integrals commute with these embeddings. If the normalizing factors of `(σ, π, t)` and
of the refined permutation at `(ξ, u t)` agree on a convergence chamber, then holomorphy of the
refined normalized operator at `u s` gives holomorphy of `N(σ, π, ·)` at `s`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis _root_.Polynomial

universe uF uV

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {B : BlockShape N} (S : BlockRefinement B) {σ : Equiv.Perm (Fin B.length)}
  {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {ξ : Blocks.{uF, max uF uV} F.canonicalTopologicalData (B.flatten S)}

local notation "T" => F.canonicalTopologicalData

/-- The flattened block of a nested label has the size of the inner block. -/
theorem flatten_size_symm (q : (i : Fin B.length) × Fin (S i).length) :
    (S q.1).size q.2 = (B.flatten S).size (B.flattenBlockEquiv S q) :=
  (B.flatten_size_flattenBlockEquiv S q).symm

/-- The outer block containing a flattened block. -/
abbrev flattenOuter : Fin (B.flatten S).length → Fin B.length :=
  fun j => ((B.flattenBlockEquiv S).symm j).1

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Holomorphy descends along fixed embeddings of the blocks into inner inductions. Let
`f i : π i → Ind(ξ_{(i, ·)}, v_{(i, ·)})` be injective, let `u(t)_{(i, j)} = t_i + v_{(i, j)}`,
and let `τ` be the refined permutation of `σ`. Suppose that for every `b` the map `u` sends some
convergence chamber of `σ` into the chamber of `τ` of parameter `b`, and that for all pair
factors the normalizing factors of `(σ, π, t)` and `(τ, ξ, u t)` agree, with nonzero numerator,
on some convergence chamber of `σ`. If `N(τ, ξ, ·)` is holomorphic at `u s`, then `N(σ, π, ·)` is
holomorphic at `s`. -/
theorem normalizedHolomorphicAt_of_fixedRefinementStageMaps
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (v : Fin (B.flatten S).length → ℂ)
    (f : FixedRefinementStageMaps T (B.flatten S) B S (B.flattenBlockEquiv S)
      (flatten_size_symm S) (J := π) (ξ := ξ) (v := v))
    (hf : ∀ i, Function.Injective (f i))
    (hchamber : ∀ b : ℝ, ∃ c : ℝ, ∀ t ∈ convergenceChamber σ c,
      affineExponents (flattenOuter S) v t ∈ convergenceChamber (refinedPermutation B S σ) b)
    (hfac : ∀ L e Lf ef, IsInversionPairFactors F ψ ν σ π L e →
      IsInversionPairFactors F ψ ν (refinedPermutation B S σ) ξ Lf ef →
      ∃ c : ℝ, ∀ t ∈ convergenceChamber σ c, normalizingNumerator T σ L t ≠ 0 ∧
        normalizingNumerator T (refinedPermutation B S σ) Lf
            (affineExponents (flattenOuter S) v t) = normalizingNumerator T σ L t ∧
        normalizingDenominator T (refinedPermutation B S σ) Lf ef
            (affineExponents (flattenOuter S) v t) = normalizingDenominator T σ L e t)
    {s : Fin B.length → ℂ}
    (hs : IsNormalizedHolomorphicAt F ψ ν (refinedPermutation B S σ) ξ
      (affineExponents (flattenOuter S) v s)) :
    IsNormalizedHolomorphicAt F ψ ν σ π s := by
  let := F.canonicalTopologicalData.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let C := B.flatten S
  let fe := B.flattenBlockEquiv S
  let τ := refinedPermutation B S σ
  have hc : ∀ i j x, B.index i ((S i).index j x) =
      C.index (fe ⟨i, j⟩) (Fin.cast (flatten_size_symm S ⟨i, j⟩) x) :=
    fun i j x => B.index_index_eq_flatten S ⟨i, j⟩ x
  have hperm : B.blockPermutation σ⁻¹ = C.blockPermutation τ⁻¹ :=
    (blockPermutation_refinedPermutation (B := B) (σ := σ) S).symm
  have hq : ∀ t : Fin B.length → ℂ,
      affineExponents (flattenOuter S) v t = fun j => v j + t (fe.symm j).1 :=
    fun t => funext fun j => add_comm _ _
  choose G hG hGL using fun t =>
    exists_shiftedRefinementStageMaps T C B S fe (flatten_size_symm S) (s := t) f (hq t) hf
  obtain ⟨-, hD, hEc, hDc, hsq⟩ := orderedRefinementInducedIntegralSquare T C B S fe
    (flatten_size_symm S) hc σ τ hperm (u := affineExponents (flattenOuter S) v) G hG
    (fixedRefinementCoefficientMap T C B S fe (flatten_size_symm S) f) hGL ν.val
  obtain ⟨L, e, hL⟩ := inversionPairFactorsExistence p F ψ ν N B π hπ σ
  obtain ⟨P₀, hP₀⟩ := unnormalizedPresentationExistence_proof p F ψ ν N B π hπ σ
  obtain ⟨R, ⟨Lf, ef, R₀, hLf, hR₀, hR⟩, hRs⟩ := hs
  have hcoarse : ∃ a : ℝ, ∀ t ∈ convergenceChamber σ a,
      P₀.IsRegularAt t ∧ IsIntertwiningIntegral («T» := T) (B := B) ν.val.measure σ π t
        (P₀.value t) := hP₀
  have hfine : ∃ b : ℝ, ∀ w ∈ convergenceChamber τ b,
      R₀.IsRegularAt w ∧ IsIntertwiningIntegral («T» := T) (B := C) ν.val.measure τ ξ w
        (R₀.value w) := hR₀
  obtain ⟨a, ha⟩ := hcoarse
  obtain ⟨b, hb⟩ := hfine
  obtain ⟨c₁, hc₁⟩ := hchamber b
  obtain ⟨c₂, hc₂⟩ := hfac L e Lf ef hL hLf
  refine normalizedHolomorphicAt_of_pullbackComparison (flattenOuter S) v hL hP₀ hR _ _ hEc _ _
    hD hDc (W := convergenceChamber σ (max a (max c₁ c₂))) (isOpen_convergenceChamber _ _)
    (convergenceChamber_nonempty _ _) ?_ hRs
  intro t ht
  have hta : t ∈ convergenceChamber σ a :=
    fun ij hij => (le_max_left _ _).trans_lt (ht ij hij)
  have ht₁ : t ∈ convergenceChamber σ c₁ :=
    fun ij hij => ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (ht ij hij)
  have ht₂ : t ∈ convergenceChamber σ c₂ :=
    fun ij hij => ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (ht ij hij)
  obtain ⟨hP₀t, hA⟩ := ha t hta
  obtain ⟨hR₀t, hAf⟩ := hb _ (hc₁ t ht₁)
  obtain ⟨hnz, hn, hd⟩ := hc₂ t ht₂
  exact ⟨hP₀t, hR₀t, hnz, hn, hd, hsq t (P₀.value t) _ hA hAf⟩

end Langlands.NormalizedIntertwining
