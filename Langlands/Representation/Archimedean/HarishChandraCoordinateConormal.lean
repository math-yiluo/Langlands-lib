import Langlands.Representation.Archimedean.ConjugationCoordinateDistribution
import Langlands.Representation.Archimedean.HarishChandraCoordinateOperator

/-! # The conormal symbol in smooth coordinates -/

noncomputable section

open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold MeasureTheory Module
open scoped ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

private theorem hasMFDerivAt_mul_at_identity :
    HasMFDerivAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2) ((1 : G), (1 : G))
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) := by
  have hm := (contMDiff_mul (G := G) I ∞).contMDiffAt (x := ((1 : G), (1 : G)))
  have hd := hm.mdifferentiableAt (by simp)
  refine hd.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  rw [mfderiv_prod_eq_add_apply hd]
  change (mfderiv I I (fun z : G ↦ z * 1) 1) p.1 +
    (mfderiv I I (fun z : G ↦ 1 * z) 1) p.2 = p.1 + p.2
  rw [show (fun z : G ↦ z * 1) = id from funext mul_one,
    show (fun z : G ↦ 1 * z) = id from funext one_mul, mfderiv_id]
  rfl

private theorem mfderiv_commutator_at_identity (g : G) :
    (mfderiv I I (fun y : G ↦ g * y * g⁻¹ * y⁻¹) 1 : E →L[ℝ] E) =
      Sub.sub (α := E →L[ℝ] E) (groupTangentConjugation I g) (ContinuousLinearMap.id ℝ E) := by
  let c (y : G) := g * y * g⁻¹ * y⁻¹
  have hc : ContMDiff I I ∞ c := (contMDiff_conjugation I g).mul (contMDiff_inv I ∞)
  have hc₁ : (c 1, (1 : G)) = ((1 : G), (1 : G)) := by simp [c]
  have hid : HasMFDerivAt I I (id : G → G) 1 (ContinuousLinearMap.id ℝ E) :=
    hasMFDerivAt_id 1
  have h := (hc₁ ▸ hasMFDerivAt_mul_at_identity I).comp (f := fun y : G ↦ (c y, y)) 1
    ((hc.mdifferentiable (by simp) 1).hasMFDerivAt.prodMk hid)
  have hfun : (fun y : G ↦ c y * y) = fun y ↦ g * y * g⁻¹ := by
    funext y
    simp [c, mul_assoc]
  have hderiv : HasMFDerivAt I I (fun y : G ↦ g * y * g⁻¹) 1
      (Add.add (α := E →L[ℝ] E) (mfderiv I I c 1) (ContinuousLinearMap.id ℝ E)) := by
    rw [← hfun]
    exact h.congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact eq_sub_of_add_eq hderiv.mfderiv.symm

/-- In chart coordinates the orbit derivative is the left regular frame applied to
`Ad(e p) - 1`. -/
theorem coordinateConjugationField_eq_leftRegularFrame {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : OpenPartialHomeomorph F G) (X : GroupLieAlgebra I G) (p : F) :
    coordinateConjugationField I e X p =
      coordinateLeftRegularFrame I e p (conjugationDifference I (e p)⁻¹ X) := by
  let g := e p
  let a (y : G) := y⁻¹ * g
  let c (y : G) := g * y * g⁻¹ * y⁻¹
  have ha : ContMDiff I I ∞ a := (contMDiff_inv I ∞).mul contMDiff_const
  have hc : ContMDiff I I ∞ c := (contMDiff_conjugation I g).mul (contMDiff_inv I ∞)
  have hc₁ : c 1 = 1 := by simp [c]
  have hfun : a ∘ c = fun y : G ↦ y * g * y⁻¹ := by
    funext y
    dsimp [a, c]
    group
  have h := mfderiv_comp 1 (ha.mdifferentiable (by simp) (c 1)) (hc.mdifferentiable (by simp) 1)
  rw [hfun, hc₁, mfderiv_commutator_at_identity I g] at h
  change mfderiv I 𝓘(ℝ, F) e.symm g (mfderiv I I (fun y : G ↦ y * g * y⁻¹) 1 X) =
    mfderiv I 𝓘(ℝ, F) e.symm g (mfderiv I I a 1 (conjugationDifference I g⁻¹ X))
  rw [h, conjugationDifference, inv_inv]
  rfl

/-- A real coordinate covector conormal to the conjugacy orbit annihilates its
infinitesimal conjugation fields. -/
def IsCoordinateConormalToConjugation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph F G) (p : F) (ξ : F →L[ℝ] ℝ) : Prop :=
  ∀ X : GroupLieAlgebra I G, ξ (coordinateConjugationField I e X p) = 0

variable [FiniteDimensional ℝ E]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔟" => Module.finBasis ℝ 𝔤
local notation "𝔠" => Module.finBasis ℝ (LieAlgebra.center ℝ 𝔤 : Submodule ℝ 𝔤)

variable {d : ℕ}
local notation "F" => EuclideanSpace ℝ (Fin d)

/-- The principal symbol of the conormal operator is nonnegative on real covectors. -/
theorem harishChandraCoordinateOperator_principalSymbol_re_nonneg
    (e : OpenPartialHomeomorph F G) (hG : IsHarishChandraClass (G := G) I) (p : F)
    (ξ : F →L[ℝ] ℝ) :
    0 ≤ ((harishChandraCoordinateOperator (d := d) I e hG).principalSymbol p ξ).re := by
  let : LieAlgebra.HasCentralRadical ℝ 𝔤 := ⟨hG.1⟩
  let η : Module.Dual ℝ 𝔤 := ξ.toLinearMap.comp (coordinateLeftRegularFrame I e p).toLinearMap
  rw [harishChandraCoordinateOperator_principalSymbol, Complex.ofReal_re]
  change 0 ≤ MvPolynomial.eval (fun i ↦ η ((𝔟) i)) (adjointTransverseCovectorPolynomial (𝔟) (𝔠))
  simp_rw [← (𝔟).dualBasis_repr η]
  rw [eval_adjointTransverseCovectorPolynomial]
  simp only [adjointFixedSpacePolynomial, map_add, map_sum, map_pow]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

variable [I.Boundaryless] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- At a regular point the real principal symbol is strictly positive on nonzero
real covectors annihilating the infinitesimal conjugation fields. -/
theorem harishChandraCoordinateOperator_principalSymbol_re_pos
    (e : OpenPartialHomeomorph F G) (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
    (hG : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    {p : F} (hp : p ∈ e.source) (hreg : IsHarishChandraRegular I (e p))
    (ξ : F →L[ℝ] ℝ) (hξ : ξ ≠ 0) (hconj : IsCoordinateConormalToConjugation I e p ξ) :
    0 < ((harishChandraCoordinateOperator (d := d) I e hG).principalSymbol p ξ).re := by
  let η : Module.Dual ℝ 𝔤 := ξ.toLinearMap.comp (coordinateLeftRegularFrame I e p).toLinearMap
  have hη : η ≠ 0 := by
    intro h
    apply hξ
    ext y
    obtain ⟨X, rfl⟩ := coordinateLeftRegularFrame_surjective I e he hs hp y
    exact LinearMap.congr_fun h X
  have hann : η ∈ (LinearMap.range (conjugationDifference I (e p))).dualAnnihilator := by
    rw [← range_conjugationDifference_inv I (e p), Submodule.mem_dualAnnihilator]
    rintro _ ⟨X, rfl⟩
    exact (congrArg ξ (coordinateConjugationField_eq_leftRegularFrame I e X p)).symm.trans (hconj X)
  have hpos := eval_harishChandraTransverseCovectorPolynomial_pos I hG μ (e p) hreg hann hη
  rw [harishChandraCoordinateOperator_principalSymbol, Complex.ofReal_re]
  change 0 < MvPolynomial.eval (fun i ↦ η ((𝔟) i)) (harishChandraTransverseCovectorPolynomial I hG)
  simp_rw [← (𝔟).dualBasis_repr η]
  exact hpos

end Langlands.Archimedean
