import Langlands.Representation.RealReductive.CompactCentreDerivedParameters
import Langlands.Representation.RealReductive.CartanWeylSubgroup
import Langlands.Representation.RealReductive.HarishChandraParameter
import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement
import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra

/-! # Cartan coroots in the Lie algebra of the zero group -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}

private theorem regularTrace_dagger (a : A) : regularTrace A (R.dagger a) = regularTrace A a := by
  let B := involutionTraceForm R.dagger
  have hB : B.Nondegenerate := by
    constructor
    · intro x hx
      by_contra hn
      exact (involutionTraceForm_self_pos R.dagger_isPositive hn).ne' (hx x)
    · intro x hx
      by_contra hn
      exact (involutionTraceForm_self_pos R.dagger_isPositive hn).ne' (hx x)
  let e := B.toDual hB
  have he : e.conj (LinearMap.mulLeft ℝ (R.dagger a)) =
      Module.Dual.transpose (R := ℝ) (LinearMap.mulLeft ℝ a) := by
    ext φ y
    change B (R.dagger a * e.symm φ) y = φ (a * y)
    rw [involutionTraceForm_mul_left, R.dagger.apply_apply]
    exact LinearMap.congr_fun (e.apply_symm_apply φ) (a * y)
  simp only [regularTrace_apply]
  rw [← LinearMap.trace_conj' (LinearMap.mulLeft ℝ (R.dagger a)) e, he,
    LinearMap.trace_transpose']

/-- Every real linear form on a Cartan has a unique trace dual with the normalization of
`IsCorootVector`. -/
theorem existsUnique_isCorootVector (hh : R.IsCartanSubalgebra h) (α : h →ₗ[ℝ] ℂ) :
    ∃! H : h, R.IsCorootVector h α H := by
  let B : LinearMap.BilinForm ℝ h := R.lieAlgebraTraceForm.restrict h.toSubmodule
  have hsymm (X Y : h) : B X Y = B Y X := by
    change R.lieAlgebraTraceForm X Y = R.lieAlgebraTraceForm Y X
    rw [R.lieAlgebraTraceForm_apply, R.lieAlgebraTraceForm_apply]
    exact Langlands.Algebra.regularTrace_mul_comm ℝ A _ _
  have hB : B.Nondegenerate := by
    constructor
    · intro X hX
      exact Subtype.ext (R.eq_zero_of_cartanTraceForm_eq_zero hh X.2
        (fun Y hY => hX ⟨Y, hY⟩))
    · intro X hX
      exact Subtype.ext (R.eq_zero_of_cartanTraceForm_eq_zero hh X.2
        (fun Y hY => (hsymm X ⟨Y, hY⟩).trans (hX ⟨Y, hY⟩)))
  let φ := -(Complex.imLm.comp α)
  let e := B.toDual hB
  have htrace (H X : h) :
      e H X = traceForm ((H : R.lieAlgebra) : A) ((X : R.lieAlgebra) : A) := by
    change B.toDual hB H X = _
    rw [LinearMap.BilinForm.toDual_def]
    change R.lieAlgebraTraceForm H X = _
    rw [R.lieAlgebraTraceForm_apply, regularTrace_apply]
    rfl
  have hdual (H : h) : e H = φ ↔ R.IsCorootVector h α H := by
    constructor
    · intro he X
      have hX := LinearMap.congr_fun he X
      rw [htrace] at hX
      change _ = -(α X).im at hX
      change -traceForm ((H : R.lieAlgebra) : A) ((X : R.lieAlgebra) : A) = (α X).im
      rw [hX, neg_neg]
    · intro he
      ext X
      rw [htrace]
      change _ = -(α X).im
      exact neg_eq_iff_eq_neg.mp (he X)
  exact ⟨e.symm φ, (hdual _).mp (e.apply_symm_apply φ), fun H hH =>
    e.injective (((hdual H).mpr hH).trans (e.apply_symm_apply φ).symm)⟩

/-- Any root vanishes on the centre of the Lie algebra inside the Cartan. -/
theorem root_apply_eq_zero_of_mem_center {α : h →ₗ[ℝ] ℂ} (hα : R.IsRoot h α) (Z : h)
    (hZ : (Z : R.lieAlgebra) ∈ LieAlgebra.center ℝ R.lieAlgebra) : α Z = 0 := by
  have hcomm (W : R.lieAlgebra) : ⁅(Z : R.lieAlgebra), W⁆ = 0 := by
    have hw := (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra
      (Z : R.lieAlgebra)).mp hZ W
    rw [← lie_skew, hw, neg_zero]
  have he (X : R.complexLieAlgebra) : ⁅(1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra), X⁆ = 0 := by
    induction X using TensorProduct.inductionOn with
    | tmul z W =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, hcomm W, TensorProduct.tmul_zero]
    | add U V hU hV =>
      let Zc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)
      rw [lie_add Zc, hU, hV, add_zero]
  obtain ⟨X, hX, hX0⟩ := (R.rootSpace h α).ne_bot_iff.mp hα.2
  have hx := he X
  rw [(mem_rootSpace (R := R) (𝔟 := h)).mp hX Z] at hx
  exact (smul_eq_zero.mp hx).resolve_right hX0

/-- The coroot vector of a Cartan root is in the Lie algebra of the zero group. -/
theorem corootVector_mem_lieZeroGroup (hh : R.IsCartanSubalgebra h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsRoot h α) :
    (R.corootVector h α : R.lieAlgebra) ∈ R.lieZeroGroup := by
  have hH := R.isCorootVector_corootVector h (R.existsUnique_isCorootVector hh α).exists
  apply R.orthogonal_lieSplitComponent_le_lieZeroGroup
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro Z hZ
  have hZh : Z ∈ h := RealReductiveGroup.center_le_cartan hh hZ.2
  have hz := R.root_apply_eq_zero_of_mem_center hα ⟨Z, hZh⟩ hZ.2
  have ht := hH ⟨Z, hZh⟩
  let X := (R.corootVector h α : R.lieAlgebra)
  have ht' : regularTrace A ((X : A) * (Z : A)) = 0 := by
    rw [hz, Complex.zero_im, neg_eq_zero] at ht
    exact ht
  have hd := R.mem_pSpace.mp (R.mem_lieSplitComponent.mp hZ).1
  have hc := (R.commute_of_mem_lieSplitComponent hZ X).eq
  have htd : regularTrace A (R.dagger (X : A) * (Z : A)) = 0 := by
    calc
      _ = regularTrace A (R.dagger ((Z : A) * (X : A))) := by
        rw [R.dagger.apply_mul, hd]
      _ = 0 := by rw [R.regularTrace_dagger, hc, ht']
  rw [R.lieTraceBilinForm_apply, involutionTraceForm_apply, hd, hc, ht', htd, add_zero]

/-- A Cartan coroot, viewed in the intersection of the Cartan with the zero Lie algebra. -/
def corootVectorInCartanZeroLieAlgebra (hh : R.IsCartanSubalgebra h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsRoot h α) : R.cartanZeroLieAlgebra h :=
  ⟨R.cartanInclusion h (R.corootVector h α), ⟨⟨R.corootVector h α, rfl⟩, by
    have hmem := R.corootVector_mem_lieZeroGroup hh hα
    rw [← R.range_zeroLieAlgebraInclusion] at hmem
    obtain ⟨Y, hY⟩ := hmem
    change ((R.corootVector h α : R.lieAlgebra) : A) ∈ R.zeroGroupLieAlgebra
    rw [← hY]
    exact Y.property⟩⟩

@[simp]
theorem cartanZeroToCartan_corootVectorInCartanZeroLieAlgebra (hh : R.IsCartanSubalgebra h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsRoot h α) :
    R.cartanZeroToCartan h (R.corootVectorInCartanZeroLieAlgebra hh hα) = R.corootVector h α :=
  (LinearEquiv.ofInjective (R.cartanInclusion h) (R.cartanInclusion_injective h)).symm_apply_apply _

/-- Regularity depends only on the restriction of the form to the zero Cartan subspace. -/
theorem isRegularParameter_iff_of_eq_on_cartanZeroLieAlgebra (hh : R.IsCartanSubalgebra h)
    {lam lam' : h →ₗ[ℝ] ℂ}
    (he : ∀ Y : R.cartanZeroLieAlgebra h,
      lam (R.cartanZeroToCartan h Y) = lam' (R.cartanZeroToCartan h Y)) :
    R.IsRegularParameter h lam ↔ R.IsRegularParameter h lam' := by
  have hpair (α : h →ₗ[ℝ] ℂ) (hα : R.IsRoot h α) : R.rootPairing h lam α = R.rootPairing h lam' α := by
    simpa only [rootPairing, R.cartanZeroToCartan_corootVectorInCartanZeroLieAlgebra hh hα] using
      congrArg Complex.im (he (R.corootVectorInCartanZeroLieAlgebra hh hα))
  exact ⟨fun hreg α hα => hpair α hα ▸ hreg α hα, fun hreg α hα => (hpair α hα).symm ▸ hreg α hα⟩

end Langlands.RealReductive.RealReductiveGroup
