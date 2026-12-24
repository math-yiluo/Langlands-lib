import Langlands.Endoscopy.Cover.GaugeInflation

/-! # Bounded pairs for gauge changes of absolute torus covers -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality

universe u v w

namespace CoverDatum.TitsSystem.AbsolutePushouts

variable {F K E : Type u} [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra F E] [Algebra K E] [IsScalarTower F K E] [IsGalois F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
  {R : Type v} [Finite R] {D : CoverDatum F K T R} {P : D.TitsSystem}
  (hP : P.Coherent) (A : P.AbsolutePushouts E)
  {W : Type w} [Group W] [TopologicalSpace W] (π : W →ₜ* (E ≃ₐ[F] E))

include hT hP in
theorem cocycle_sq (p : D.Gauge) : A.t p ^ 2 = 1 :=
  inflated_cocycle_sq F K E T hT _ (hP.1 p) _ (A.inflation p)

include hT hP in
theorem exists_boundedGaugeChange [FiniteDimensional F K] (p r : D.Gauge)
    (hsq : ∀ s, D.gaugeChange r p s ^ 2 = 1) :
    ∃ b : BoundedPairs (torusAction F E T) π,
      negativeDifferential _ π b = A.t r / A.t p ∧
      (∀ w, restrictDual F K E T ((BoundedPairs.rep _ π b).val.2 w) =
        D.gaugeChange r p ((π w).restrictNormal K)) ∧ b ^ 2 = 1 := by
  let e := restrictDualEquiv F K E T hT
  let σ := (AlgEquiv.restrictNormalHom (F := F) (K₁ := E) K).comp π.toMonoidHom
  have hσ : Continuous σ := (continuous_restrictNormalHom_of_finiteDimensional F K E).comp π.continuous
  let f : C(W, AnalyticDual (torusAction F E T)) :=
    ⟨fun w => e.symm (D.gaugeChange r p (σ w)),
      e.symm.continuous.comp ((hP.2.1 r p).1.continuous.comp hσ)⟩
  have hf (w) : restrictDual F K E T (f w) = D.gaugeChange r p (σ w) := e.apply_symm_apply _
  let d := A.t r / A.t p
  have hd : d ^ 2 = 1 := by
    unfold d
    rw [div_pow, A.cocycle_sq hT hP, A.cocycle_sq hT hP, div_one]
  have hd' (w v) : restrictDual F K E T (lCocycle d (π w, π v)) =
      lCocycle (P.cocycle p) (σ w, σ v) / lCocycle (P.cocycle r) (σ w, σ v) := by
    have hi : d⁻¹ = d := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, hd])
    have hrev : d = A.t p / A.t r := hi.symm.trans (inv_div _ _)
    rw [hrev]
    change restrictDual F K E T (lCocycle (A.t p) (π w, π v) / lCocycle (A.t r) (π w, π v)) = _
    rw [map_div, A.inflation, A.inflation]
    rfl
  have hbd : IsBoundedCochain f := by
    refine ⟨Set.range (fun s => e.symm (D.gaugeChange r p s)), Set.finite_range _ |>.isCompact, ?_⟩
    exact fun w => ⟨σ w, rfl⟩
  have he (w v) : f (w * v) = f w * (π w • f v) * lCocycle d (π w, π v) := by
    apply e.injective
    change restrictDual F K E T (f (w * v)) = restrictDual F K E T
      (f w * (π w • f v) * lCocycle d (π w, π v))
    rw [hf, map_mul, map_mul (restrictDual F K E T), map_mul (restrictDual F K E T),
      restrictDual_smul F K E T hT, hf, hf, hd', ← mul_div_assoc, eq_div_iff_mul_eq', mul_comm]
    exact (hP.2.1 r p).2 (σ w) (σ v)
  let b := (BoundedPairs.rep _ π).symm ⟨(d, f), hbd, he⟩
  refine ⟨b, rfl, hf, ?_⟩
  apply (BoundedPairs.rep _ π).injective
  apply Subtype.ext
  change (d, f) ^ 2 = (1 : TwoCocycle (torusAction F E T) × C(W, AnalyticDual (torusAction F E T)))
  apply Prod.ext
  · exact hd
  · change f ^ 2 = 1
    apply ContinuousMap.ext
    intro w
    change f w ^ 2 = 1
    apply e.injective
    change restrictDual F K E T (f w ^ 2) = restrictDual F K E T 1
    rw [map_pow, hf, hsq, map_one]

end CoverDatum.TitsSystem.AbsolutePushouts

end Langlands.Endoscopy.Cover
