import Langlands.Representation.NormalizedIntertwining.SquareIntegrableHolomorphy
import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPoint
import Langlands.Representation.NormalizedIntertwining.RefinementInversions
import Langlands.Representation.NormalizedIntertwining.AffineRestriction
import Langlands.Representation.NormalizedIntertwining.RestrictedCocycle
import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness
import Langlands.Representation.CuspidalSupport.MinimalJacquetProof

/-!
# Normalized operators on blocks refined into square-integrable factors

Let each irreducible admissible block `π_i` be isomorphic to a normalized product of twists
`δ_{i,l}[v_{i,l}]` of irreducible unitarizable square-integrable representations. If the
refined parameter `t` with entries `s_i + v_{i,l}` satisfies `-1 < Re(t_a - t_b)` for
`a < b`, the coarse operator `N(σ, π, s)` is holomorphic and all its values are nonzero.
These properties carry over to an affine restriction with integral linear part.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

set_option maxHeartbeats 1000000 in
/-- Two values at the same point of a restricted normalized family coincide. -/
theorem restrictedNormalizedValue_unique
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {ι : Type} [Fintype ι] {θ : (ι → ℂ) → Fin B.length → ℂ} {s : ι → ℂ}
    {A A' : InducedMap F.canonicalTopologicalData B π (θ s) (permutedBlocks σ π)
      (permutedParameter σ (θ s))}
    (hA : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν σ π) θ) s A)
    (hA' : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν σ π) θ) s A') :
    A = A' := by
  obtain ⟨R, ⟨P, hP, hr⟩, hreg, rfl⟩ := hA
  obtain ⟨R', ⟨P', hP', hr'⟩, hreg', rfl⟩ := hA'
  have hU₁ : IsOpen {t | P.IsRegularAt (θ t)} ∧ Dense {t | P.IsRegularAt (θ t)} :=
    ⟨((isEntire_regularEval _ P.den).isOpen_ne_zero).preimage hr.1, hr.2.1⟩
  have hU₂ : IsOpen {t | P'.IsRegularAt (θ t)} ∧ Dense {t | P'.IsRegularAt (θ t)} :=
    ⟨((isEntire_regularEval _ P'.den).isOpen_ne_zero).preimage hr'.1, hr'.2.1⟩
  have hU₃ : IsOpen {t | R.IsRegularAt t} ∧ Dense {t | R.IsRegularAt t} :=
    ⟨(isEntire_regularEval _ R.den).isOpen_ne_zero,
      (isEntire_regularEval _ R.den).dense_ne_zero R.den_ne_zero⟩
  have hU₄ : IsOpen {t | R'.IsRegularAt t} ∧ Dense {t | R'.IsRegularAt t} :=
    ⟨(isEntire_regularEval _ R'.den).isOpen_ne_zero,
      (isEntire_regularEval _ R'.den).dense_ne_zero R'.den_ne_zero⟩
  have hU := isOpen_dense_inter (isOpen_dense_inter hU₁ hU₂) (isOpen_dense_inter hU₃ hU₄)
  obtain ⟨t₀, ht₀⟩ := hU.2.nonempty
  have hcross := RationalFamily.cross_eq_of_eventuallyEq R R' (t₀ := t₀) (by
    filter_upwards [hU.1.mem_nhds ht₀] with t ht
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := ht
    change P.IsRegularAt (θ t) at h₁
    change P'.IsRegularAt (θ t) at h₂
    change R.IsRegularAt t at h₃
    change R'.IsRegularAt t at h₄
    refine ⟨h₃, h₄, ?_⟩
    have e₁ := RationalFamily.num_eq_smul_value_of_isRestrictionOf hr h₁
    have e₂ := RationalFamily.num_eq_smul_value_of_isRestrictionOf hr' h₂
    have hPP := RationalFamily.value_eq_of_cross_eq P P'
      (normalizedPresentation_cross_eq hP hP' (θ t)) h₁ h₂
    change (R.denAt t)⁻¹ • R.num t = (R'.denAt t)⁻¹ • R'.num t
    rw [e₁, e₂, hPP, smul_smul, smul_smul, inv_mul_cancel₀ h₃, inv_mul_cancel₀ h₄])
  exact RationalFamily.value_eq_of_cross_eq R R' (hcross s) hreg hreg'

/-- If the full normalized family is holomorphic at `θ₀ s` with nonzero values and `θ₀`
is affine with integral linear part, then its restriction along `θ₀` is holomorphic at `s`
with nonzero values. -/
theorem restricted_holomorphic_ne_zero_of_normalized
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {ι : Type} [Fintype ι] (θ₀ : (ι → ℂ) → Fin B.length → ℂ) (c : Fin B.length → ℂ)
    (n : Fin B.length → ι → ℤ) (hθ₀ : ∀ t, θ₀ t = fun i => c i + ∑ k, (n i k : ℂ) * t k)
    {s : ι → ℂ} (hhol : IsNormalizedHolomorphicAt F ψ ν σ π (θ₀ s))
    (hne : ∀ A, IsNormalizedValue F ψ ν σ π (θ₀ s) A → A ≠ 0) :
    IsHolomorphicAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν σ π) θ₀) s ∧
      ∀ A, IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν σ π) θ₀) s A →
        A ≠ 0 := by
  obtain ⟨P, hP, hreg⟩ := hhol
  refine ⟨isHolomorphicAt_restricted_of_isRegularAt hP θ₀ c n hθ₀ hreg, fun A hA => ?_⟩
  have hv := isValueAt_restricted_of_isRegularAt hP θ₀ c n hθ₀ hreg
  rw [restrictedNormalizedValue_unique ψ ν hA hv]
  exact hne _ ⟨P, hP, hreg, rfl⟩

/-- If the coarse parameter satisfies `-ε < Re(s_i - s_j)` for `i < j` and the shifts satisfy
`|v| < 1/2` and `ε ≤ 1 - 2|v|`, then `-1 < Re(t_a - t_b)` for `a < b` in the refined
parameter `t`. -/
theorem refinedParameter_neg_one_lt {N : ℕ} {B : BlockShape N} (S : BlockRefinement B)
    (v : ∀ i, Fin (S i).length → ℝ) (ε : ℝ)
    (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (s : Fin B.length → ℂ) (hs : ∀ i j : Fin B.length, i < j → -ε < (s i - s j).re)
    (a b : Fin (B.flatten S).length) (hab : a < b) :
    -1 < (refinedParameter B S v s a - refinedParameter B S v s b).re := by
  let x := (B.flattenBlockEquiv S).symm a
  let y := (B.flattenBlockEquiv S).symm b
  have hxy : B.flattenBlockEquiv S x < B.flattenBlockEquiv S y := by
    simpa only [x, y, Equiv.apply_symm_apply] using hab
  have hx := hv x.1 x.2
  have hy := hv y.1 y.2
  have hx₁ := abs_lt.mp hx.1
  have hy₁ := abs_lt.mp hy.1
  have hx₂ := neg_abs_le (v x.1 x.2)
  have hy₂ := le_abs_self (v y.1 y.2)
  change -1 < (s x.1 + (v x.1 x.2 : ℂ) - (s y.1 + (v y.1 y.2 : ℂ))).re
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  rcases (B.flattenBlockEquiv_lt_iff S x y).mp hxy with h | ⟨h, _⟩
  · have hsij := hs _ _ h
    simp only [Complex.sub_re] at hsij
    linarith
  · have hsxy : s x.1 = s y.1 := congrArg s h
    rw [hsxy]
    linarith

set_option maxHeartbeats 1000000 in
/-- Coarse holomorphy and nonvanishing from a refinement into square-integrable factors:
if all pairs `a < b` of the refined parameter have real difference greater than `-1`, then
`N(σ, π, s)` is holomorphic and each of its values is nonzero. -/
theorem squareIntegrableRefinement_holomorphic_ne_zero
    (hR : RefinedIntertwiningAtPointStatement.{uF, uV})
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (S : BlockRefinement B) (δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ)
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧
        IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i)))
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ a b : Fin (B.flatten S).length, a < b →
      -1 < (refinedParameter B S v s a - refinedParameter B S v s b).re) :
    IsNormalizedHolomorphicAt F ψ ν σ π s ∧
      ∀ A, IsNormalizedValue F ψ ν σ π s A → A ≠ 0 := by
  let T := F.canonicalTopologicalData
  let D := Parabolic.flattenedSmoothFamily F T B S δ
  let e := B.flattenBlockEquiv S
  let t : Fin (B.flatten S).length → ℂ := fun a => s (e.symm a).1 + (v (e.symm a).1 (e.symm a).2 : ℂ)
  have hD (a : Fin (B.flatten S).length) :
      letI := T.topology
      Representation.IsIrreducible (D a).representation ∧ (D a).IsAdmissible ∧
        IsUnitarizable (D a).representation ∧ T.IsSquareIntegrable (D a).representation :=
    ⟨(hδ (e.symm a).1 (e.symm a).2).1, (hδ (e.symm a).1 (e.symm a).2).2.2.isAdmissible,
      (hδ (e.symm a).1 (e.symm a).2).2.1, (hδ (e.symm a).1 (e.symm a).2).2.2⟩
  let τ := refinedPermutation B S σ
  have hFine : IsNormalizedHolomorphicAt F ψ ν τ D t :=
    normalizedHolomorphic_of_neg_one_lt hcoc htemp ψ ν D hD τ t
      (fun ij hij => hs ij.1 ij.2 ((mem_permutationInversions_iff _ _ _).mp hij).1)
  have hcoarse := hR p F ψ ν N B π S δ v hπ
    (fun i l => ⟨(hδ i l).1, (hδ i l).2.2.isAdmissible⟩) hiso σ s hFine
  refine ⟨hcoarse.1, fun A hA hzero => ?_⟩
  obtain ⟨P', hP', hreg'⟩ := hFine
  have hA' : IsNormalizedValue F ψ ν τ D t (P'.value t) := ⟨P', hP', hreg', rfl⟩
  obtain ⟨src, tgt, hcomm⟩ := hcoarse.2 A (P'.value t) hA hA'
  apply normalizedValue_ne_zero_of_neg_one_lt hcoc htemp ψ ν D hD τ t hs (P'.value t) hA'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := src.surjective x
  subst hzero
  change (P'.value t) (src f) = 0
  rw [hcomm f]
  change tgt 0 = 0
  exact map_zero tgt

end Langlands.NormalizedIntertwining
