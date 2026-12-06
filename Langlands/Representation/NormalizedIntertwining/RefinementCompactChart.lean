import Langlands.Representation.NormalizedIntertwining.RefinementInducedEquiv
import Langlands.Representation.NormalizedIntertwining.PresentationUniqueness
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Compact charts in normalized induction in stages -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear Geometric

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B D : BlockShape N} {π : Blocks.{uF, uV} T B} {δ : Blocks.{uF, uW} T D}

/-- Postcompose the values in the compact chart with one linear map of
coefficient spaces. -/
def mapCompactChart (L : BlockTensor T B π →ₗ[ℂ] BlockTensor T D δ) :
    CompactChart T B π →ₗ[ℂ] CompactChart T D δ where
  toFun x k := L (x k)
  map_add' x y := funext fun k => map_add L (x k) (y k)
  map_smul' c x := funext fun k => map_smul L c (x k)

variable {ι : Type*} {s : ι → Fin B.length → ℂ} {t : ι → Fin D.length → ℂ}

/-- A fixed linear map on the full compact chart that realizes inversion of
an induced equivalence at one parameter. -/
def inverseCompactChart (z₀ : ι)
    (E : letI := T.topology
      ∀ z, (induced T B π (s z)).representation.Equiv (induced T D δ (t z)).representation) :
    CompactChart T D δ →ₗ[ℂ] CompactChart T B π :=
  letI := T.topology
  compactRestriction.comp ((E z₀).symm.toLinearEquiv.toLinearMap.comp
    (compactRestriction (π := δ) (s := t z₀)).leftInverse)

/-- If the forward equivalences act by a fixed linear map on the compact
charts, the inverse chart map from any one parameter works at every parameter. -/
theorem inverseCompactChart_apply (z₀ : ι)
    (E : letI := T.topology
      ∀ z, (induced T B π (s z)).representation.Equiv (induced T D δ (t z)).representation)
    (L : CompactChart T B π →ₗ[ℂ] CompactChart T D δ)
    (hL : letI := T.topology
      ∀ z x, compactRestriction (E z x) = L (compactRestriction x)) :
    letI := T.topology
    ∀ z y, inverseCompactChart z₀ E (compactRestriction y) =
      compactRestriction ((E z).symm y) := by
  let := T.topology
  intro z y
  let x := (E z).symm y
  let x₀ := extendParameter x (s z₀)
  have hx₀ : compactRestriction x₀ = compactRestriction x :=
    compactRestriction_extendParameter x (s z₀)
  have hy : compactRestriction (E z₀ x₀) = compactRestriction y := by
    rw [hL, hx₀, ← hL z, Representation.Equiv.apply_symm_apply]
  have hker : LinearMap.ker (compactRestriction (π := δ) (s := t z₀)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (compactRestriction_injective (t z₀))
  rw [← hy]
  change compactRestriction ((E z₀).symm
    ((compactRestriction (π := δ) (s := t z₀)).leftInverse
      (compactRestriction (E z₀ x₀)))) = _
  rw [LinearMap.leftInverse_apply_of_inj hker, Representation.Equiv.symm_apply_apply]
  exact hx₀

variable (T B) (S : BlockRefinement B)

/-- Refining the compact restriction applies the fixed coefficient map at
each element of the maximal compact subgroup. -/
theorem compactRestriction_refinementSourceEquiv
    (π : Blocks.{uF, max uF uV} T B) (δ : ∀ i, Blocks.{uF, uV} T (S i))
    (v : ∀ i, Fin (S i).length → ℝ) :
    letI := T.topology
    ∀ (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i))
      (s : Fin B.length → ℂ) (f : induced T B π s),
      compactRestriction (refinementSourceEquiv T B S π δ v s e f) =
        mapCompactChart (refinementCoefficientEval T B S π δ v e) (compactRestriction f) := by
  let := T.topology
  intro e s f
  funext k
  exact refinementSourceEquiv_eval T B S π δ v s e f k

end Langlands.NormalizedIntertwining
