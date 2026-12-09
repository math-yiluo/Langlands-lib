import Langlands.Covering.GenuineCuspidalWhittaker.Vanishing
import Langlands.Global.GeneralLinearBlockUnipotentQuotient

/-! # Vanishing from a cuspidal piece of a local representation

Let `E` be a cover of `GL_{r+1}(𝔸_K)` with a lift family `U` of the block unipotent radicals, and
let `T` send the vectors of a representation `ρ` of a group `G₀` to continuous functions on `E`
that are left invariant under the rational lift `s`, intertwining `ρ` with right translation
through a homomorphism `j : G₀ →* E`. Suppose a subspace `W` is stable under a subgroup `P₀` and
is contained, for every proper two-block shape, in the span of the vectors `ρ u w - w` with
`w ∈ W` and `u` in a subgroup `R` of `G₀` that `j` sends into the lifted radical of that shape.

* `constantTermIntegral_lift_mul`: the constant-term integral of a continuous `s`-invariant
  function is invariant under left translation by the lifted radical.
* `constantTermIntegral_eq_zero_of_cuspidalPiece`: at every point `y * j g` with `g ∈ P₀` and `y`
  commuting with `j(G₀)`, the constant terms of `T w`, `w ∈ W`, vanish.
* `CompatibleBorelLift.eq_zero_of_cuspidalPiece`: if moreover the points of a subgroup `H` as in
  the vanishing theorem `eq_zero_of_borelWhittakerCoefficient_eq_zero` have this form and the
  Whittaker coefficients of all `T x` vanish on `H`, then every `T w`, `w ∈ W`, vanishes on `H`.
-/

noncomputable section

universe u v

open MeasureTheory

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.Global Langlands.GeneralLinear Langlands.Automorphic.CuspidalWhittaker
open Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [ContinuousMul E]
  {p : E →* AdelicGL K (r + 1)} {s : RationalGL K (r + 1) →* E} (U : UnipotentLiftFamily p s)

omit [ContinuousMul E] in
/-- The constant-term integral along a lifted radical is invariant under left translation by
that radical. -/
theorem constantTermIntegral_lift_mul {a b : ℕ} (h : a + b = r + 1) {φ : E → ℂ}
    (hφ : ∀ γ e, φ (s γ * e) = φ e) (Y : Matrix (Fin a) (Fin b) (Adeles K)) (e : E) :
    ∫ X, constantTermIntegrand (U.lift h) φ (U.lift h (Multiplicative.ofAdd Y) * e) X
        ∂(matrixQuotientHaar K a b) =
      ∫ X, constantTermIntegrand (U.lift h) φ e X ∂(matrixQuotientHaar K a b) := by
  let : MeasurableSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := borel _
  have : BorelSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := ⟨rfl⟩
  have := matrixQuotientHaar_isAddHaarMeasure K a b
  have htranslate (q : Matrix (Fin a) (Fin b) (AdeleQuotient K)) :
      constantTermIntegrand (U.lift h) φ (U.lift h (Multiplicative.ofAdd Y) * e) q =
        constantTermIntegrand (U.lift h) φ e (q + matrixQuotientMap Y) := by
    rw [← matrixQuotientMap_matrixLift q, ← GeneralLinearBlockUnipotent.matrixQuotientMap_add,
      constantTermIntegrand_mk (U.lift_rational h) hφ,
      constantTermIntegrand_mk (U.lift_rational h) hφ, ofAdd_add, map_mul, mul_assoc]
  simp only [htranslate]
  exact integral_add_right_eq_self _ _

variable {G₀ : Type*} [Group G₀] (j : G₀ →* E)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G₀ V) (T : V →ₗ[ℂ] (E → ℂ))

/-- The constant-term integral at `e` of `T x`, as a linear form in `x`. -/
def constantTermIntegralForm (hTc : ∀ x, Continuous (T x))
    (hTs : ∀ x γ e, T x (s γ * e) = T x e) {a b : ℕ} (h : a + b = r + 1) (e : E) : V →ₗ[ℂ] ℂ where
  toFun x := ∫ X, constantTermIntegrand (U.lift h) (T x) e X ∂(matrixQuotientHaar K a b)
  map_add' x x' := by
    rw [← integral_add
      (integrable_constantTermIntegrand (U.lift_rational h) (hTs x) (hTc x) (U.continuous_lift h) e)
      (integrable_constantTermIntegrand (U.lift_rational h) (hTs x') (hTc x')
        (U.continuous_lift h) e)]
    congr 1
    funext X
    simp [constantTermIntegrand]
  map_smul' c x := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    congr 1
    funext X
    simp [constantTermIntegrand]

/-- Let `W` be stable under `P₀` and contained in the span of the vectors `ρ u w - w` with
`w ∈ W` and `u ∈ R`, where `j` sends `R` into the lifted radical of the two-block shape `h`.
Then the constant term along that radical of `T w`, `w ∈ W`, vanishes at every point `y * j g`
with `g ∈ P₀` and `y` commuting with `j(G₀)`. -/
theorem constantTermIntegral_eq_zero_of_cuspidalPiece (hTc : ∀ x, Continuous (T x))
    (hTs : ∀ x γ e, T x (s γ * e) = T x e) (hTρ : ∀ g x e, T (ρ g x) e = T x (e * j g))
    (P₀ R : Subgroup G₀) {a b : ℕ} (h : a + b = r + 1)
    (hR : ∀ u ∈ R, ∃ Y, j u = U.lift h (Multiplicative.ofAdd Y)) (W : Submodule ℂ V)
    (hWP : ∀ g ∈ P₀, ∀ w ∈ W, ρ g w ∈ W)
    (hWR : W ≤ Submodule.span ℂ {v | ∃ u ∈ R, ∃ w ∈ W, v = ρ u w - w})
    {y : E} (hy : ∀ g, y * j g = j g * y) {g : G₀} (hg : g ∈ P₀) {w : V} (hw : w ∈ W) :
    ∫ X, constantTermIntegrand (U.lift h) (T w) (y * j g) X ∂(matrixQuotientHaar K a b) = 0 := by
  have hshift : ∀ x, constantTermIntegrand (U.lift h) (T x) (y * j g) =
      constantTermIntegrand (U.lift h) (T (ρ g x)) y := by
    intro x
    funext X
    simp only [constantTermIntegrand, hTρ, mul_assoc]
  rw [hshift]
  have hspan : Submodule.span ℂ {v | ∃ u ∈ R, ∃ w ∈ W, v = ρ u w - w} ≤
      LinearMap.ker (constantTermIntegralForm U T hTc hTs h y) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, w', -, rfl⟩
    obtain ⟨Y, hY⟩ := hR u hu
    change constantTermIntegralForm U T hTc hTs h y (ρ u w' - w') = 0
    rw [map_sub, sub_eq_zero]
    change ∫ X, constantTermIntegrand (U.lift h) (T (ρ u w')) y X ∂(matrixQuotientHaar K a b) =
      ∫ X, constantTermIntegrand (U.lift h) (T w') y X ∂(matrixQuotientHaar K a b)
    have hpt : constantTermIntegrand (U.lift h) (T (ρ u w')) y =
        constantTermIntegrand (U.lift h) (T w') (U.lift h (Multiplicative.ofAdd Y) * y) := by
      funext X
      simp only [constantTermIntegrand, hTρ, mul_assoc]
      rw [hy u, hY]
    rw [hpt, constantTermIntegral_lift_mul U h (hTs w')]
  exact hspan (hWR (hWP g hg w hw))

namespace CompatibleBorelLift

variable {U} (L : CompatibleBorelLift U)

/-- Vanishing from a local cuspidal piece. Let `H` be a subgroup as in
`eq_zero_of_borelWhittakerCoefficient_eq_zero` (it contains the lifted upper unipotent group and
the lifted rational mirabolic matrices) whose elements have the form `y * j g` with `g ∈ P₀` and
`y` commuting with `j(G₀)`. Let `W` be stable under `P₀` and, for every proper two-block shape,
contained in the span of the vectors `ρ u w - w` with `w ∈ W` and `u` in a subgroup that `j`
sends into the lifted radical of that shape. If the Whittaker coefficients of all `T x` vanish on `H`, then
every `T w`, `w ∈ W`, vanishes on `H`. -/
theorem eq_zero_of_cuspidalPiece {H : Subgroup E} (hH : ∀ u, L.toHom u ∈ H)
    (hHs : ∀ γ : RationalGL K (r + 1), IsMir r γ.val → s γ ∈ H)
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ x, ψ x ≠ 1)
    (hTc : ∀ x, Continuous (T x)) (hTs : ∀ x γ e, T x (s γ * e) = T x e)
    (hTρ : ∀ g x e, T (ρ g x) e = T x (e * j g))
    (P₀ : Subgroup G₀) (R : ∀ {a b : ℕ}, a + b = r + 1 → Subgroup G₀)
    (hR : ∀ {a b : ℕ} (h : a + b = r + 1), 0 < a → 0 < b →
      ∀ u ∈ R h, ∃ Y, j u = U.lift h (Multiplicative.ofAdd Y))
    (hHdec : ∀ e ∈ H, ∃ y, (∀ g, y * j g = j g * y) ∧ ∃ g ∈ P₀, e = y * j g)
    (W : Submodule ℂ V) (hWP : ∀ g ∈ P₀, ∀ w ∈ W, ρ g w ∈ W)
    (hWR : ∀ {a b : ℕ} (h : a + b = r + 1), 0 < a → 0 < b →
      W ≤ Submodule.span ℂ {v | ∃ u ∈ R h, ∃ w ∈ W, v = ρ u w - w})
    (hW : ∀ x, ∀ e ∈ H, borelWhittakerCoefficient U ψ (T x) e = 0) :
    ∀ w ∈ W, ∀ e ∈ H, T w e = 0 := by
  intro w hw
  refine L.eq_zero_of_borelWhittakerCoefficient_eq_zero hH hHs ψ hψc hψK hψ1 (hTc w) (hTs w)
    ?_ (hW w)
  intro a b h ha hb e he
  obtain ⟨y, hy, g, hg, rfl⟩ := hHdec e he
  exact constantTermIntegral_eq_zero_of_cuspidalPiece U j ρ T hTc hTs hTρ P₀ (R h) h
    (hR h ha hb) W hWP (hWR h ha hb) hy hg hw

end CompatibleBorelLift

end Langlands.Covering.GenuineAutomorphic
