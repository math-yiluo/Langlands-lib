import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.Endoscopy.LocalHeight
import Langlands.GroupScheme.IntegralModel.LocalCompactPoints
import Langlands.GroupScheme.Reductive.Basic
import Langlands.Representation.Plancherel.RationalCharacterTopology

/-! # Logarithmic heights of rational points in twisted chambers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Plancherel Langlands.AlgebraicGeometry.PointTopology

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {X : Type v} {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

local instance twistedHeightTopology (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

/-- Characters of the Levi invariant under the automorphism on rational points. -/
def fixedCharacters (M : GroupScheme (Spec (CommRingCat.of F)))
    (θ : rationalPoints M ≃* rationalPoints M) :=
  {χ : rationalCharacters M // ∀ m, rationalCharacterEval χ (θ m) = rationalCharacterEval χ m}

/-- Models, the twisted Levi, height coordinates, and the Iwasawa hypotheses
used to evaluate the local height independently of the decomposition. -/
structure TwistedHeightData (B : TwistedSpace (rationalPoints G) X) (U : TwistedUnit B)
    (M : GroupScheme (Spec (CommRingCat.of F))) (R : Finset E) (a : Submodule ℝ E) where
  ambient : LocalFieldIntegralModel F G
  levi : LocalFieldIntegralModel F M
  redG : IsReductive ambient.group
  redM : IsReductive levi.group
  level : U.K = ambient.integralPoints
  embedM : rationalPoints M →* rationalPoints G
  injective : Function.Injective embedM
  θ : rationalPoints M ≃* rationalPoints M
  twist : ∀ m, embedM (θ m) = B.ad U.origin (embedM m)
  levelM : U.K.comap embedM = levi.integralPoints
  project : (rationalCharacters M →+ ℝ) →ₗ[ℝ] a
  pair : fixedCharacters M θ → StrongDual ℝ a
  separates : ∀ x y, (∀ χ, pair χ x = pair χ y) → x = y
  evaluate : ∀ (χ : fixedCharacters M θ) (h : rationalCharacters M →+ ℝ),
    pair χ (project h) = h χ.val
  N : Finset E → Subgroup (rationalPoints G)
  normalizes : ∀ P ∈ parabolics R a, ∀ m u, u ∈ N P → embedM m * u * (embedM m)⁻¹ ∈ N P
  integral : ∀ P ∈ parabolics R a, ∀ u ∈ N P, ∀ m, u * embedM m ∈ U.K → m ∈ levi.integralPoints
  factor : ∀ P ∈ parabolics R a, ∀ g, ∃ m, ∃ u ∈ N P, ∃ k ∈ U.K, g = u * embedM m * k

namespace TwistedHeightData

variable {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {R : Finset E} {a : Submodule ℝ E} (D : TwistedHeightData B U M R a)

/-- The projection of the logarithmic rational character map. -/
def leviHeight (m : rationalPoints M) : a :=
  D.project (localHeight M m).toAdd

/-- Choose a Levi factor on each chamber. The extension by zero elsewhere
does not enter the chamber sum. -/
def height (g : rationalPoints G) (P : Finset E) : a := by
  classical
  exact if h : P ∈ parabolics R a then D.leviHeight (D.factor P h g).choose else 0

omit [IsAffine M.X.left] in
theorem leviHeight_mul (m n : rationalPoints M) :
    D.leviHeight (m * n) = D.leviHeight m + D.leviHeight n := by
  simp [leviHeight, map_mul]

theorem leviHeight_integral (m : rationalPoints M) (hm : m ∈ D.levi.integralPoints) :
    D.leviHeight m = 0 := by
  have hk := compactSubgroup_le_rationalCommonNormKernel M D.levi.integralPoints
    (IntegralModel.isCompact_integralPoints_localField D.levi) hm
  rw [← rationalNormLogarithm_ker M, MonoidHom.mem_ker] at hk
  simp [leviHeight, localHeight, hk]

theorem height_eq {P : Finset E} (hP : P ∈ parabolics R a)
    {u : rationalPoints G} (hu : u ∈ D.N P) (m : rationalPoints M)
    {k : rationalPoints G} (hk : k ∈ U.K) :
    D.height (u * D.embedM m * k) P = D.leviHeight m := by
  classical
  unfold height
  rw [dite_eq_left hP]
  let n := (D.factor P hP (u * D.embedM m * k)).choose
  obtain ⟨u', hu', k', hk', he⟩ : ∃ u' ∈ D.N P, ∃ k' ∈ U.K,
      u * D.embedM m * k = u' * D.embedM n * k' := (D.factor P hP _).choose_spec
  have he' : (D.embedM (m⁻¹) * (u⁻¹ * u') * (D.embedM (m⁻¹))⁻¹) * D.embedM (m⁻¹ * n) =
      k * k'⁻¹ := by
    calc
      _ = (u * D.embedM m)⁻¹ * (u' * D.embedM n * k') * k'⁻¹ := by rw [map_mul, map_inv]; group
      _ = _ := by rw [← he]; group
  have hx := D.integral P hP _
    (D.normalizes P hP m⁻¹ _ ((D.N P).mul_mem ((D.N P).inv_mem hu) hu')) (m⁻¹ * n)
    (he'.symm ▸ U.K.mul_mem hk (U.K.inv_mem hk'))
  have h := D.leviHeight_integral _ hx
  change D.leviHeight n = _
  calc
    _ = D.leviHeight (m * (m⁻¹ * n)) := by rw [mul_inv_cancel_left]
    _ = D.leviHeight m := by rw [D.leviHeight_mul, h, add_zero]

theorem height_pair {P : Finset E} (hP : P ∈ parabolics R a)
    {u : rationalPoints G} (hu : u ∈ D.N P) (m : rationalPoints M)
    {k : rationalPoints G} (hk : k ∈ U.K) (χ : fixedCharacters M D.θ) :
    Real.exp (D.pair χ (D.height (u * D.embedM m * k) P)) =
      LocalField.residueNormalizedAbsoluteValue F (rationalCharacterEval χ.val m : F) := by
  rw [D.height_eq hP hu m hk, leviHeight, D.evaluate]
  exact exp_localHeight M m χ.val

theorem height_mul {P : Finset E} (hP : P ∈ parabolics R a)
    (m : rationalPoints M) (g : rationalPoints G) {k : rationalPoints G} (hk : k ∈ U.K) :
    D.height (D.embedM m * g * k) P = D.leviHeight m + D.height g P := by
  obtain ⟨n, u, hu, k', hk', rfl⟩ := D.factor P hP g
  have he : D.embedM m * (u * D.embedM n * k') * k =
      (D.embedM m * u * (D.embedM m)⁻¹) * D.embedM (m * n) * (k' * k) := by rw [map_mul]; group
  rw [he, D.height_eq hP (D.normalizes P hP m u hu) _ (U.K.mul_mem hk' hk),
    D.leviHeight_mul, D.height_eq hP hu n hk']

theorem height_right (g : rationalPoints G) {k : rationalPoints G} (hk : k ∈ U.K) :
    D.height (g * k) = D.height g := by
  classical
  funext P
  by_cases hP : P ∈ parabolics R a
  · simpa [leviHeight] using D.height_mul hP 1 g hk
  · simp [height, hP]

theorem weight_right (g : rationalPoints G) {k : rationalPoints G} (hk : k ∈ U.K) :
    twistedWeight R a (D.height (g * k)) = twistedWeight R a (D.height g) := by
  rw [D.height_right g hk]

end TwistedHeightData
end Langlands.Endoscopy.Weighted
