import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealKernel
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallProductTests

/-! # From the real root integral on rotation orbits to product tests -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.RealKernel

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open Langlands.LocalFactor.Archimedean.RealSwapGamma
open Langlands.Archimedean.RealBlockFourierFinite Langlands.Archimedean.RealBlockMultiplier
open Langlands.Archimedean.RealSwapLandingRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open private continue_eq from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallProductTests
open _root_.MeasureTheory Set Filter
open scoped Real _root_.Topology

universe u v b d i

private theorem generic {s : ℂ} (hs : s.im ≠ 0) (e : Fin 2) : IsGenericParameter s e.val := by
  constructor <;> intro m hm <;> apply hs <;> rw [hm] <;> simp

private theorem continuous_gamma {s : ℂ} (hs : s.im ≠ 0) : ContinuousAt Complex.Gammaℝ s := by
  have h : Complex.Gammaℝ s ≠ 0 := by
    intro he
    obtain ⟨n, rfl⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
    exact hs (by simp)
  have h₀ : ContinuousAt Complex.Gammaℝ⁻¹ s :=
    Complex.differentiable_Gammaℝ_inv.continuous.continuousAt
  simpa only [inv_inv] using h₀.inv₀ (inv_ne_zero h)

private theorem continuous_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {s : ℂ}
    (h : ∀ k ∈ S, ContinuousAt (f k) s) : ContinuousAt (fun u => ∑ k ∈ S, f k u) s :=
  tendsto_finsetSum (f := f) (a := fun k => f k s) S fun k hk => (h k hk).tendsto

set_option maxHeartbeats 800000 in
theorem continuous_value (e : Fin 2) (N : ℕ) (F : ℝ → ℂ) (t : ℝ) {s : ℂ} (hs : s.im ≠ 0) :
    ContinuousAt (fun u => value e N u F t) s := by
  have h₁ : (s + (e.val : ℂ)).im ≠ 0 := by simpa using hs
  have h₂ : (s + (e.val : ℂ) + 1).im ≠ 0 := by simpa using hs
  have hn : Complex.Gammaℝ (s + (e.val : ℂ) + 1) ≠ 0 := by
    intro he
    obtain ⟨n, he⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
    exact h₂ (by rw [he]; simp)
  unfold value lowest realStep rotationFourierMultiplier
  simp only [inv_div]
  have h₃ : ContinuousAt (fun u => Complex.Gammaℝ (u + (e.val : ℂ))) s :=
    (continuous_gamma h₁).comp (f := fun u => u + (e.val : ℂ)) (x := s) (by fun_prop)
  have h₄ : ContinuousAt (fun u => Complex.Gammaℝ (u + (e.val : ℂ) + 1)) s :=
    (continuous_gamma h₂).comp (f := fun u => u + (e.val : ℂ) + 1) (x := s) (by fun_prop)
  refine (continuousAt_const.mul (h₃.div h₄ hn)).mul (continuousAt_const.mul ?_)
  refine continuous_sum _ fun k _ => ?_
  refine (continuousAt_const.mul ?_).mul continuousAt_const
  have hm (m : ℕ) : ContinuousAt (fun u => genericSeq u e.val m) s :=
    (analyticAt_genericSeq _ _ fun j _ => genericSeq_denom_ne_zero_of_ne (generic hs e).2 j).continuousAt
  unfold genericMultiplier Langlands.Archimedean.RealBlockMultiplier.extend
  split_ifs
  · exact hm _
  · exact continuousAt_const.mul (hm _)

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}
  {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
  {x : P.ComplexDual} {y : Q.ComplexDual} {z : ℂ}
  {X : ℝ → Module.Dual ℂ (P.normalizedInductionSmooth σ x)}
  {Y : ℝ → Module.Dual ℂ (Q.normalizedInductionSmooth τ y)}
  {e : Fin 2} {g : ℂ → ℂ}

/-- On each compact-finite input the source orbit has finite degree and fixed parity.
The target evaluations are computed on a convergence set in cotangent coordinates. -/
structure Orbit (x : P.ComplexDual) (y : Q.ComplexDual)
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z)))
    (X : ℝ → Module.Dual ℂ (P.normalizedInductionSmooth σ x))
    (Y : ℝ → Module.Dual ℂ (Q.normalizedInductionSmooth τ y)) (e : Fin 2) (g : ℂ → ℂ) : Prop where
  finite : ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
    ∃ N, (fun t => X t F) ∈ trigPoly N
  parity : ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
    ∀ t, X (t + π) F = (-1 : ℂ) ^ e.val * X t F
  integral : ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact, ∀ t,
    ∃ a : ℂ, ∃ᶠ z in 𝓝[≠] a, 0 < (g z).re ∧ ∃ f : ℝ → ℂ,
      Y t (inPicture x y (A z) F) = (∫ r, f r) ∧
      ∀ θ ∈ Ioo 0 π, f (cotan θ) = (Real.sin θ : ℂ) ^ (g z + 1) * X (θ + (t - π / 2)) F

private theorem test_linear
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hA : MeromorphicTests A) (hc : ContinuousTestsAt A z)
    {F : P.normalizedInductionSmooth σ x} (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact)
    (L : Module.Dual ℂ (Q.normalizedInductionSmooth τ y)) :
    MeromorphicOn (fun w => L (inPicture x y (A w) F)) univ ∧
    ContinuousAt (fun w => L (inPicture x y (A w) F)) z := by
  obtain ⟨n, V, T, _, he⟩ := inPicture_expansion x y A ha hF
  have h (w : ℂ) : L (inPicture x y (A w) F) =
      ∑ j, pictureCoefficient x y A F (T j) w * L (V j) := by
    rw [he w, map_sum]
    simp only [map_smul, smul_eq_mul, pictureCoefficient]
  simp only [h]
  exact ⟨MeromorphicOn.fun_sum fun j _ => show MeromorphicOn _ _ from
    fun w _ => (hA x y F (T j) w).mul (MeromorphicAt.const _ _),
    continuous_sum _ fun j _ => (hc x y F (T j)).mul continuousAt_const⟩

set_option maxHeartbeats 800000 in
theorem Orbit.eval (h : Orbit x y A X Y e g)
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hA : MeromorphicTests A) (hc : ContinuousTestsAt A z)
    (hg : Differentiable ℂ g) (hz : (g z).im ≠ 0)
    {F : P.normalizedInductionSmooth σ x} (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact)
    {N : ℕ} (hN : (fun t => X t F) ∈ trigPoly N) (t : ℝ) :
    Y t (inPicture x y (A z) F) = value e N (g z) (fun s => X s F) t := by
  obtain ⟨hm, hcon⟩ := test_linear ha hA hc hF (Y t)
  obtain ⟨a, he⟩ := h.integral F hF t
  refine continue_eq hm (g := fun w => value e N (g w) (fun s => X s F) t) (a := a)
    (fun w _ => meromorphic_value e N _ _ (hg.analyticAt w)) ?_ hcon
    ((continuous_value e N _ _ hz).comp (hg.continuous.continuousAt))
  refine he.mono fun w hw => ?_
  obtain ⟨hu, f, hf, hcot⟩ := hw
  exact hf.trans (integral_eq hN (h.parity F hF) hu t f hcot)

set_option maxHeartbeats 1200000 in
theorem Orbit.product (h : Orbit x y A X Y e g) (h' : Orbit y x B Y X e (-g))
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hb : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hA : MeromorphicTests A) (hB : MeromorphicTests B)
    (hc : ContinuousTestsAt A z) (hd : ContinuousTestsAt B z)
    (hg : Differentiable ℂ g) (hz : (g z).im ≠ 0)
    {F : P.normalizedInductionSmooth σ x} (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact)
    (t : ℝ) : X t (inPicture x x ((B z).comp (A z)) F) = (realPair e (g z))⁻¹ * X t F := by
  obtain ⟨N, hN⟩ := h.finite F hF
  have he := funext (h.eval hb hA hc hg hz hF hN)
  have hN' : (fun t => Y t (inPicture x y (A z) F)) ∈ trigPoly N := by
    rw [he]
    exact value_mem _ _ _ _
  have hz' : ((-g) z).im ≠ 0 := by simpa using hz
  rw [inPicture_comp x y, h'.eval ha hB hd hg.neg hz' (inPicture_kFinite x y (A z) hF) hN' t,
    he, Pi.neg_apply]
  exact opposite hN (h.parity F hF) (generic hz e) t

set_option maxHeartbeats 1200000 in
theorem productTests {ι : Type i} {D : WallSpectrum}
    (X : ι → ℝ → Module.Dual ℂ (P.normalizedInductionSmooth σ x))
    (Y : ι → ℝ → Module.Dual ℂ (Q.normalizedInductionSmooth τ y))
    (sep : ∀ F V, (∀ j, X j 0 F = X j 0 V) → F = V)
    (h : ∀ j, Orbit x y A (X j) (Y j) e g) (h' : ∀ j, Orbit y x B (Y j) (X j) e (-g))
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hb : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hA : CurveRegularity A) (hB : CurveRegularity B)
    (hg : Differentiable ℂ g) (hreg : ∃ a, (g a).im ≠ 0)
    (hD : ∀ z, D.density z = realPair e (g z)) : ProductTests D x A B := by
  intro F hF L
  obtain ⟨a, ha'⟩ := hreg
  have hin : ∀ᶠ z in 𝓝[≠] a, (g z).im ≠ 0 :=
    ((Complex.continuous_im.comp hg.continuous).continuousAt.eventually_ne ha').filter_mono
      nhdsWithin_le_nhds
  refine ⟨a, Filter.Eventually.frequently ?_⟩
  filter_upwards [hA.2.1 a, hB.2.1 a, hin] with z hc hd hz
  have he : inPicture x x ((B z).comp (A z)) F = (D.density z)⁻¹ • F := by
    apply sep
    intro j
    rw [map_smul, smul_eq_mul, hD]
    exact (h j).product (h' j) ha hb hA.1 hB.1 hc hd hg hz hF 0
  unfold pictureCoefficient
  rw [he, map_smul, map_smul, smul_eq_mul]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.RealKernel
