import Langlands.Endoscopy.Weighted.LieIntegral
import Langlands.Endoscopy.Weighted.WeightTransportProof

/-! # Change of representative in a normalized weighted Lie integral -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open ActionOrbital MeasureTheory QuotientIntegration MulAction
open scoped NNReal

universe u v w i j

/-- A Lie algebra automorphism conjugates `ad x` to `ad (e x)` and their kernels,
so the determinants modulo the kernels agree. -/
theorem lieDiscriminant_lieEquiv (F : Type*) [Field F] {L : Type*} [LieRing L]
    [LieAlgebra F L] (e : L ≃ₗ⁅F⁆ L) (x : L) :
    lieDiscriminant F (e x) = lieDiscriminant F x := by
  let A := LieAlgebra.ad F L x
  let B := LieAlgebra.ad F L (e x)
  let l : L ≃ₗ[F] L := e.toLinearEquiv
  have hBA : ∀ z, B (l z) = l (A z) := fun z => by
    simp only [B, A, l, LieAlgebra.ad_apply, LieEquiv.coe_toLinearEquiv, LieEquiv.map_lie]
  have hker : (LinearMap.ker A).map (l : L →ₗ[F] L) = LinearMap.ker B := by
    ext z
    rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, LinearMap.mem_ker,
      LinearMap.mem_ker]
    conv_rhs => rw [← l.apply_symm_apply z, hBA]
    exact (LinearEquiv.map_eq_zero_iff l).symm
  let q := Submodule.Quotient.equiv (LinearMap.ker A) (LinearMap.ker B) l hker
  show LinearMap.det ((LinearMap.ker B).mapQ (LinearMap.ker B) B _) =
    LinearMap.det ((LinearMap.ker A).mapQ (LinearMap.ker A) A _)
  rw [← LinearMap.det_conj _ q]
  congr 1
  apply Submodule.linearMap_qext
  ext z
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
    LinearEquiv.coe_coe, q, Submodule.Quotient.equiv_symm, Submodule.Quotient.equiv_apply]
  rw [← hBA, LinearEquiv.apply_symm_apply]

/-- The orbit point `g⁻¹ • x` is unchanged by `[g] ↦ [r g]` when `y = r • x`. -/
theorem orbitFunction_change {G : Type*} [Group G] {X : Type*} [MulAction G X]
    {x y : X} {r : G} (hr : r • x = y) {A : Type*} (f : X → A)
    (E : LeftQuotient (stabilizer G x) → LeftQuotient (stabilizer G y))
    (hE : ∀ g : G, E (Quotient.mk _ g) = Quotient.mk _ (r * g))
    (q : LeftQuotient (stabilizer G x)) :
    orbitFunction G y f (E q) = orbitFunction G x f q := by
  induction q using Quotient.inductionOn with
  | h g =>
    rw [hE]
    change f ((r * g)⁻¹ • y) = f (g⁻¹ • x)
    rw [← hr, mul_inv_rev, mul_smul, inv_smul_smul]

/-- A common translation of the vertices preserves the hull volume. -/
theorem arthurWeight_add_const {I : Type u} [Finite I] {V : Type v} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (t : V) (y : I → V) :
    arthurWeight μ (fun p => t + y p) = arthurWeight μ y := by
  have hμ : μ = (1 : ℝ≥0) • μ.map (LinearEquiv.refl ℝ V) := by
    rw [one_smul, show ⇑(LinearEquiv.refl ℝ V) = id from rfl, Measure.map_id]
  have h := weightTransport μ μ (LinearEquiv.refl ℝ V) 1 one_pos hμ 1 one_pos t y
  simpa only [one_smul, LinearEquiv.refl_apply, NNReal.coe_one, one_pow, one_mul] using h

/-- The normalized weighted Lie integral is unchanged by a change of representative
`y = r • x` that is also the image of `x` under a Lie algebra automorphism, with a
measure-preserving quotient transport `[g] ↦ [r g]` and vertices translated by a
common vector at each coset. -/
theorem lieClassChange : LieClassChangeStatement.{u, v, w, i, j} := by
  intro F _ _ _ _ L _ _ _ G _ _ x y r hr ⟨e, he⟩ f _ _ ν ν' E hE hEν I _ V _ _ _ _ _ μ _ Y Y' hY
  unfold weightedLieIntegral
  have hdisc : lieDiscriminantFactor F y = lieDiscriminantFactor F x := by
    unfold lieDiscriminantFactor
    rw [← he, lieDiscriminant_lieEquiv]
  rw [hdisc]
  congr 1
  unfold arthurIntegral
  rw [← hEν.integral_comp' (arthurIntegrand μ Y' (orbitFunction G y f))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  obtain ⟨t, ht⟩ := hY q
  have hw : arthurWeight μ (Y' (E q)) = arthurWeight μ (Y q) := by
    rw [show Y' (E q) = fun p => t + Y q p from funext ht, arthurWeight_add_const]
  simp only [arthurIntegrand, hw, orbitFunction_change hr f E hE q]

end Langlands.Endoscopy.Weighted
