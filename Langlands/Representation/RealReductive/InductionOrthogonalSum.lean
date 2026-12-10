import Langlands.Representation.RealReductive.InducedRepresentation
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Finite orthogonal sums under normalized induction

At a fixed parabolic and exponent, a bounded intertwiner of the inducing Hilbert
representations acts by postcomposition on the smooth sections of the induced
picture. The same pointwise formula on the ambient `L²` spaces restricts to
their Hilbert closures. Orthogonal coefficient inclusions and their adjoints
then give the finite orthogonal sum on the induced spaces.
-/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory
open scoped BigOperators InnerProductSpace

universe u v w w' i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

namespace ParabolicPair

variable (P : ParabolicPair R) (ν : P.ComplexDual)
  {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v, w'} P.zeroLeviSubgroup}

section Intertwiner

variable (A : σ.Space →L[ℂ] τ.Space)
  (hA : ∀ m x, A (σ.action m x) = τ.action m (A x))

private def postcomposeSmooth (F : P.normalizedInductionSmooth σ ν) :
    P.normalizedInductionSmooth τ ν := by
  refine ⟨fun x => A (F.1 x), ?_, fun x m X n => ?_⟩
  · obtain ⟨D, hD0, hDc, hDd⟩ := F.2.1
    refine ⟨fun l x => A (D l x), funext fun x => ?_, fun l => A.continuous.comp (hDc l),
      fun X l x => (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ (hDd X l x)⟩
    change A (D [] x) = A (F.1 x)
    rw [hD0]
  · change A (F.1 (x * m * P.coverA (MonoidHom.id G) X * n)) =
      Complex.exp (-(ν X + (P.rho X : ℂ))) • τ.action (P.coverMIdHom m⁻¹) (A (F.1 x))
    rw [F.2.2 x m X n, map_smul]
    exact congrArg (_ • ·) (hA (P.coverMIdHom m⁻¹) (F.1 x))

private theorem postcomposeLp_restrict (F : P.normalizedInductionSmooth σ ν) :
    A.compLpL 2 R.maximalCompactHaar (P.normalizedInductionRestrict σ ν F) =
      P.normalizedInductionRestrict τ ν (P.postcomposeSmooth ν A hA F) := by
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (P.normalizedInductionRestrict σ ν F),
    P.coeFn_normalizedInductionRestrict σ ν F,
    P.coeFn_normalizedInductionRestrict τ ν (P.postcomposeSmooth ν A hA F)] with k hA' hF hF'
  rw [hA', hF, hF']
  rfl

/-- A bounded Levi intertwiner acts on the normalized induced space by pointwise
postcomposition in the compact picture. -/
def normalizedInductionMap :
    P.normalizedInductionSpace σ ν →L[ℂ] P.normalizedInductionSpace τ ν := by
  let T := A.compLpL 2 R.maximalCompactHaar
  have hmap : Set.MapsTo T (LinearMap.range (P.normalizedInductionRestrict σ ν))
      (LinearMap.range (P.normalizedInductionRestrict τ ν)) := by
    rintro _ ⟨F, rfl⟩
    exact ⟨P.postcomposeSmooth ν A hA F, (P.postcomposeLp_restrict ν A hA F).symm⟩
  exact T.restrict (fun _ hx => (hmap.closure T.continuous) hx)

theorem coeFn_normalizedInductionMap (f : P.normalizedInductionSpace σ ν) :
    (P.normalizedInductionMap ν A hA f : Lp τ.Space 2 R.maximalCompactHaar)
      =ᵐ[R.maximalCompactHaar] fun k => A ((f : Lp σ.Space 2 R.maximalCompactHaar) k) :=
  A.coeFn_compLpL f.1

private theorem normalizedInductionMap_embed (F : P.normalizedInductionSmooth σ ν) :
    P.normalizedInductionMap ν A hA (P.normalizedInductionEmbed σ ν F) =
      P.normalizedInductionEmbed τ ν (P.postcomposeSmooth ν A hA F) :=
  Subtype.ext (P.postcomposeLp_restrict ν A hA F)

theorem normalizedInductionMap_intertwines (g : G) (f : (P.normalizedInduction σ ν).Space) :
    P.normalizedInductionMap ν A hA ((P.normalizedInduction σ ν).action g f) =
      (P.normalizedInduction τ ν).action g (P.normalizedInductionMap ν A hA f) := by
  refine congrFun ((P.denseRange_normalizedInductionEmbed σ ν).equalizer
    ((P.normalizedInductionMap ν A hA).continuous.comp
      ((P.normalizedInduction σ ν).action g).continuous)
    (((P.normalizedInduction τ ν).action g).continuous.comp
      (P.normalizedInductionMap ν A hA).continuous) (funext fun F => ?_)) f
  change P.normalizedInductionMap ν A hA ((P.normalizedInduction σ ν).action g
    (P.normalizedInductionEmbed σ ν F)) =
      (P.normalizedInduction τ ν).action g
        (P.normalizedInductionMap ν A hA (P.normalizedInductionEmbed σ ν F))
  rw [P.normalizedInduction_action_embed, normalizedInductionMap_embed,
    normalizedInductionMap_embed, P.normalizedInduction_action_embed]
  rfl

end Intertwiner

private def normalizedInductionIsometry (j : σ.Space →ₗᵢ[ℂ] τ.Space)
    (hj : ∀ m x, j (σ.action m x) = τ.action m (j x)) :
    P.normalizedInductionSpace σ ν →ₗᵢ[ℂ] P.normalizedInductionSpace τ ν := by
  let J := P.normalizedInductionMap ν j.toContinuousLinearMap hj
  refine J.toLinearMap.isometryOfInner fun f g => ?_
  change ⟪(J f : Lp τ.Space 2 R.maximalCompactHaar),
      (J g : Lp τ.Space 2 R.maximalCompactHaar)⟫_ℂ =
    ⟪(f : Lp σ.Space 2 R.maximalCompactHaar), (g : Lp σ.Space 2 R.maximalCompactHaar)⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [P.coeFn_normalizedInductionMap ν j.toContinuousLinearMap hj f,
    P.coeFn_normalizedInductionMap ν j.toContinuousLinearMap hj g] with k hf hg
  rw [hf, hg]
  exact j.inner_map_map _ _

/-- Normalized induction at a fixed parabolic and exponent preserves finite
orthogonal decompositions of the inducing Hilbert representation. -/
theorem normalizedInduction_orthogonalSum {ι : Type i} [Fintype ι]
    (pieces : ι → HilbertRepresentation.{v, w'} P.zeroLeviSubgroup)
    (j : (a : ι) → (pieces a).Space →ₗᵢ[ℂ] σ.Space)
    (hj : ∀ a m x, j a ((pieces a).action m x) = σ.action m (j a x))
    (horth : ∀ a b, a ≠ b → ∀ x y, ⟪j a x, j b y⟫_ℂ = 0)
    (hsum : Function.Surjective (fun x : (a : ι) → (pieces a).Space => ∑ a, j a (x a))) :
    ∃ J : (a : ι) → (P.normalizedInduction (pieces a) ν).Space →ₗᵢ[ℂ]
        (P.normalizedInduction σ ν).Space,
      (∀ a g x, J a ((P.normalizedInduction (pieces a) ν).action g x) =
        (P.normalizedInduction σ ν).action g (J a x)) ∧
      (∀ a b, a ≠ b → ∀ x y, ⟪J a x, J b y⟫_ℂ = 0) ∧
      Function.Surjective (fun x : (a : ι) → (P.normalizedInduction (pieces a) ν).Space =>
        ∑ a, J a (x a)) := by
  classical
  let J (a : ι) := P.normalizedInductionIsometry ν (j a) (hj a)
  refine ⟨J, fun a => P.normalizedInductionMap_intertwines ν (j a).toContinuousLinearMap (hj a),
    ?_, ?_⟩
  · intro a b hab f g
    change P.normalizedInductionSpace (pieces a) ν at f
    change P.normalizedInductionSpace (pieces b) ν at g
    let T (c : ι) := P.normalizedInductionMap ν (j c).toContinuousLinearMap (hj c)
    change ⟪(T a f : Lp σ.Space 2 R.maximalCompactHaar),
      (T b g : Lp σ.Space 2 R.maximalCompactHaar)⟫_ℂ = 0
    rw [L2.inner_def]
    calc
      _ = ∫ _ : R.maximalCompact, (0 : ℂ) ∂R.maximalCompactHaar := by
        apply integral_congr_ae
        filter_upwards [P.coeFn_normalizedInductionMap ν (j a).toContinuousLinearMap (hj a) f,
          P.coeFn_normalizedInductionMap ν (j b).toContinuousLinearMap (hj b) g] with k hf hg
        rw [hf, hg]
        exact horth a b hab _ _
      _ = 0 := integral_zero _ _
  · let q (a : ι) : σ.Space →L[ℂ] (pieces a).Space := (j a).toContinuousLinearMap.adjoint
    have hq_apply (a : ι) (x : (b : ι) → (pieces b).Space) :
        q a (∑ b, j b (x b)) = x a := by
      apply ext_inner_right ℂ
      intro z
      change ⟪(j a).toContinuousLinearMap.adjoint (∑ b, j b (x b)), z⟫_ℂ = ⟪x a, z⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left, sum_inner, Finset.sum_eq_single a]
      · exact (j a).inner_map_map _ _
      · exact fun b _ hba => horth b a hba _ _
      · simp
    have hq_sum (y : σ.Space) : ∑ a, j a (q a y) = y := by
      obtain ⟨x, rfl⟩ := hsum y
      simp only [hq_apply]
    have hq (a : ι) (m : P.zeroLeviSubgroup) (y : σ.Space) :
        q a (σ.action m y) = (pieces a).action m (q a y) := by
      obtain ⟨x, rfl⟩ := hsum y
      rw [hq_apply, map_sum]
      simp_rw [← hj]
      exact hq_apply a (fun b => (pieces b).action m (x b))
    intro f
    change P.normalizedInductionSpace σ ν at f
    let f' (a : ι) := P.normalizedInductionMap ν (q a) (hq a) f
    refine ⟨f', ?_⟩
    have hpoint (a : ι) : (J a (f' a) : Lp σ.Space 2 R.maximalCompactHaar)
        =ᵐ[R.maximalCompactHaar] fun k => j a (q a ((f : Lp σ.Space 2 R.maximalCompactHaar) k)) :=
      (P.coeFn_normalizedInductionMap ν (j a).toContinuousLinearMap (hj a) (f' a)).trans
        ((P.coeFn_normalizedInductionMap ν (q a) (hq a) f).mono fun _ hk => congrArg (j a) hk)
    apply Subtype.ext
    change (↑(∑ a, J a (f' a)) : Lp σ.Space 2 R.maximalCompactHaar) = ↑f
    rw [Submodule.coe_sum]
    apply Lp.ext
    refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
    filter_upwards [ae_all_iff.mpr hpoint] with k hk
    simpa only [hk] using hq_sum ((f : Lp σ.Space 2 R.maximalCompactHaar) k)

end ParabolicPair

end Langlands.RealReductive
