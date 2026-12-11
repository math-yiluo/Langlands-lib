import Langlands.Algebra.HarishChandra.CartanVermaSpectrum
import Langlands.Analysis.SmoothGeometricWord
import Langlands.Representation.Archimedean.HarishChandraEnvelopingAdjoint
import Langlands.Representation.Archimedean.RightEnvelopingSlice

/-! # Central differentiation of a regular Cartan expansion -/

set_option autoImplicit false

noncomputable section

open Filter Function Langlands.Analysis Langlands.Geometry.Manifold
open scoped BigOperators ContDiff Manifold TensorProduct Topology

namespace Langlands.Archimedean

open Langlands.Algebra.HarishChandra SmoothCartesianGerm

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤ℂ)
local notation "Test" => ManifoldTestFunction I G

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

variable {H : LieSubalgebra ℂ (ComplexGroupLieAlgebra (𝓘(ℝ, E)) G)}
  {X : H} (B : SortedWeightBasis H X)

/-- The linear weight of a negative root letter, in the coordinates of the Cartan slice. -/
def cartanSliceRootForm (e : ℂ ⊗[ℝ] F ≃ₗ[ℂ] H) (i : B.NegativeLetterIndex) :
    ℂ ⊗[ℝ] F →ₗ[ℂ] ℂ :=
  (weightForm (weightSpace_ne_bot_of_mem (B.mem i) (B.b.ne_zero i))).comp e.toLinearMap

omit [FiniteDimensional ℝ F] [T2Space G] in
@[simp] theorem cartanSliceRootForm_apply (e : ℂ ⊗[ℝ] F ≃ₗ[ℂ] H)
    (i : B.NegativeLetterIndex) (v : ℂ ⊗[ℝ] F) :
    cartanSliceRootForm B e i v = B.w i (e v) := rfl

/-- On a translated Cartan slice, a central derivative of a locally invariant
function multiplies each geometric exponential term by its Verma central
scalar. The exponents in the expansion are the highest weights. -/
theorem rightEnvelopingEvaluation_center_of_cartanExpansion
    (hC : IsSplitCartan H) (hX : IsRealRegular H X) (hab : IsLieAbelian H)
    (χ : F → G) (hχ : ContMDiff J I ∞ χ) (h₀ : χ 0 = 1)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (e : ℂ ⊗[ℝ] F ≃ₗ[ℂ] H)
    (he : ∀ v, ((sliceTangent χ).toLinearMap.baseChange ℂ) v = (e v : 𝔤ℂ))
    (b : G) (a : Fin B.n → ℂ) (ha : ∀ i, a i = 1 → realWeight B.w X i = 0)
    (hAdH : ∀ h : H, complexGroupAdjoint I b (h : 𝔤ℂ) = h)
    (hAd : ∀ i, complexGroupAdjoint I b (B.b i) = a i • B.b i)
    (f : Test) (hf : IsConjugationInvariantNear (f : G → ℂ) b)
    {A : Type*} [Fintype A] (ν : A → H →ₗ[ℂ] ℂ) (κ : A → ℂ)
    (hexp : ∀ᶠ y in 𝓝 (0 : F), (f : G → ℂ) (b * χ y) =
      ∑ j, geometricExponential ((ν j).comp e.toLinearMap) (cartanSliceRootForm B e)
        (fun i => a i) (κ j) y)
    (z : Subalgebra.center ℂ U) :
    rightEnvelopingEvaluation b f (z : U) =
      ∑ j, highestWeightVermaCentralCharacter hC hX (ν j) z *
        geometricExponential ((ν j).comp e.toLinearMap) (cartanSliceRootForm B e)
          (fun i => a i) (κ j) 0 := by
  let T := rightEnvelopingEvaluation b f
  let Q := rightEnvelopingSliceEvaluation (fun y => b * χ y) (contMDiff_const.mul hχ) 0 f
  let g (j : A) := geometricExponential ((ν j).comp e.toLinearMap) (cartanSliceRootForm B e)
    (fun i => a i) (κ j)
  have hneg (i : B.NegativeLetterIndex) : a i ≠ 1 := fun hi => (ne_of_lt i.2) (ha i hi)
  let γ (j : A) : SmoothCartesianGerm (0 : F) :=
    ofFunction (g j) (contDiffAt_geometricExponential _ _ _ _ hneg)
  have hQ : Q 1 = ∑ j, γ j := by
    let val : SmoothCartesianGerm (0 : F) →+* Germ (𝓝 (0 : F)) ℂ :=
      { toFun := Subtype.val
        map_one' := rfl
        map_zero' := rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    apply Subtype.ext
    change Germ.ofFun ((rightRegularTestEnvelopingAction 1 f : G → ℂ) ∘ (fun y => b * χ y)) =
      val (∑ j, γ j)
    rw [map_one, Module.End.one_apply, map_sum,
      show (∑ j, val (γ j)) = Germ.coeRingHom (𝓝 (0 : F)) (∑ j, g j) by
        rw [map_sum]
        rfl]
    apply Germ.coe_eq.mpr
    filter_upwards [hexp] with y hy
    simpa only [Finset.sum_apply, comp_apply, g] using hy
  have heval (u : U) : eval 0 (Q u) = T u := by
    change (rightRegularTestEnvelopingAction u f : G → ℂ) (b * χ 0) =
      (rightRegularTestEnvelopingAction u f : G → ℂ) b
    rw [h₀, mul_one]
  have hwords (w : List H) :
      Q (w.map (fun h : H => ι (h : 𝔤ℂ))).prod = complexDirectionalWord 0 e.symm w (Q 1) := by
    induction w with
    | nil => rfl
    | cons h w ih =>
      change Q (ι (h : 𝔤ℂ) * (w.map (fun h : H => ι (h : 𝔤ℂ))).prod) =
        complexDirectional 0 (e.symm h) (complexDirectionalWord 0 e.symm w (Q 1))
      rw [← ih]
      have hident := he (e.symm h)
      rw [e.apply_symm_apply] at hident
      simpa only [hident] using rightEnvelopingSliceEvaluation_directional χ hχ h₀ hadd
        b 0 f (w.map (fun h : H => ι (h : 𝔤ℂ))).prod (e.symm h)
  have hg (j : A) (w : List H) :
      eval 0 (complexDirectionalWord 0 e.symm w (γ j)) =
        κ j * B.highestWeightVermaWordValue (ν j) a w := by
    simpa only [γ, g, SortedWeightBasis.highestWeightVermaWordValue,
      SortedWeightBasis.highestWeightVermaWordPolynomial, LinearMap.comp_apply,
      LinearEquiv.coe_coe, e.apply_symm_apply, cartanSliceRootForm_apply] using
      eval_complexDirectionalWord_geometricExponential ((ν j).comp e.toLinearMap)
        (cartanSliceRootForm B e) (fun i => a i) (κ j) hneg e.symm w
  have hw (w : List H) : T (w.map (fun h : H => ι (h : 𝔤ℂ))).prod =
      ∑ j, κ j * B.highestWeightVermaWordValue (ν j) a w := by
    rw [← heval, hwords, hQ, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => hg j w
  let tw := adjointEnveloping I b
  have hH (h : H) : tw (ι (h : 𝔤ℂ)) = ι (h : 𝔤ℂ) := by
    change adjointEnveloping I b (ι (h : 𝔤ℂ)) = _
    rw [adjointEnveloping, UniversalEnvelopingAlgebra.lift_ι_apply]
    change ι (complexGroupAdjoint I b h) = _
    rw [hAdH]
  have hF (i : Fin B.n) : tw (ι (B.b i)) = a i • ι (B.b i) := by
    change adjointEnveloping I b (ι (B.b i)) = _
    rw [adjointEnveloping, UniversalEnvelopingAlgebra.lift_ι_apply]
    change ι (complexGroupAdjoint I b (B.b i)) = _
    rw [hAd, map_smul]
  have hT (i : Fin B.n) (v : U) : T (ι (B.b i) * v) = a i * T (v * ι (B.b i)) := by
    change rightEnvelopingEvaluation b f (ι (B.b i) * v) = _
    rw [harishChandraRadialConjugationTrace b f hf, hAd, map_smul, mul_smul_comm, map_smul]
    rfl
  change T (z : U) = ∑ j, highestWeightVermaCentralCharacter hC hX (ν j) z * g j 0
  rw [B.central_value_eq_sum_of_vermaWordValues hab a tw hH hF ha hC hX ν κ T hT hw]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (hg j []).symm

end Langlands.Archimedean
