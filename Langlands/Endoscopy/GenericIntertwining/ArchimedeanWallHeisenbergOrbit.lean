import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergConvolution
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealOrbit

/-! # Product tests from compact orbits for a multipliable root -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open Langlands.LocalFactor.Archimedean.RealSwapGamma
open private continue_eq from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallProductTests
open private test_linear from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealOrbit
open _root_.MeasureTheory Set Filter
open ComplexKernel (SU power pairing eq_zero_of_power)
open scoped ComplexKernel _root_.Topology

universe u v b d i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}
  {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
  {x : P.ComplexDual} {y : Q.ComplexDual} {z : ℂ}
  {X : P.normalizedInductionSmooth σ x →ₗ[ℂ] C(SU, ℂ)}
  {Y : Q.normalizedInductionSmooth τ y →ₗ[ℂ] C(SU, ℂ)}
  {m : ℤ} {e : Fin 2} {g : ℂ → ℂ}

/-- Agreement of compact restrictions with the angle integral on an accumulating set. -/
structure Orbit (x : P.ComplexDual) (y : Q.ComplexDual)
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z)))
    (X : P.normalizedInductionSmooth σ x →ₗ[ℂ] C(SU, ℂ))
    (Y : Q.normalizedInductionSmooth τ y →ₗ[ℂ] C(SU, ℂ)) (m : ℤ) (g : ℂ → ℂ) : Prop where
  integral : ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
    ∃ a : ℂ, ∃ᶠ z in 𝓝[≠] a, 0 < (g z).re ∧ (g z).im ≠ 0 ∧
      Y (inPicture x y (A z) F) = convolution m (g z) (X F)

set_option maxHeartbeats 600000 in
theorem Orbit.eval (h : Orbit x y A X Y m g)
    (heven : Even (m + 1 - (e.val : ℤ)))
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hA : MeromorphicTests A) (hc : ContinuousTestsAt A z)
    (hg : Differentiable ℂ g) (hz : (g z).im ≠ 0)
    {F : P.normalizedInductionSmooth σ x} (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact)
    (μ : Measure SU) [μ.IsHaarMeasure] (v : Fin 2 → ℂ) (j l : ℕ) :
    pairing μ (power v j l) (Y (inPicture x y (A z) F)) =
      eigenvalue m e j l (g z) * pairing μ (power v j l) (X F) := by
  let L := pairing μ (power v j l)
  obtain ⟨hm, hcon⟩ := test_linear ha hA hc hF (L.toLinearMap.comp Y)
  obtain ⟨a, he⟩ := h.integral F hF
  refine continue_eq hm (g := fun w => eigenvalue m e j l (g w) * L (X F)) (a := a)
    (fun w _ => (meromorphic_eigenvalue m e j l (hg.analyticAt w)).mul (MeromorphicAt.const _ _))
    ?_ hcon (((continuous_eigenvalue m e j l hz).comp hg.continuous.continuousAt).mul continuousAt_const)
  refine he.mono fun w hw => ?_
  obtain ⟨hr, hn, he⟩ := hw
  change L (Y _) = _
  rw [he]
  exact pairing_convolution μ heven hr hn v j l (X F)

set_option maxHeartbeats 900000 in
theorem Orbit.product (h : Orbit x y A X Y m g) (h' : Orbit y x B Y X m (-g))
    (heven : Even (m + 1 - (e.val : ℤ)))
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hb : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hA : MeromorphicTests A) (hB : MeromorphicTests B)
    (hc : ContinuousTestsAt A z) (hd : ContinuousTestsAt B z)
    (hg : Differentiable ℂ g) (hz : (g z).im ≠ 0)
    {F : P.normalizedInductionSmooth σ x} (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact) :
    X (inPicture x x ((B z).comp (A z)) F) = (inducedPair m.natAbs (g z / 2) * realPair e (g z))⁻¹ • X F := by
  have hz' : ((-g) z).im ≠ 0 := by simpa using hz
  rw [inPicture_comp x y]
  apply sub_eq_zero.mp
  apply eq_zero_of_power Measure.haar
  intro v j l
  rw [map_sub, map_smul, smul_eq_mul, h'.eval heven ha hB hd hg.neg hz'
    (inPicture_kFinite x y (A z) hF), h.eval heven hb hA hc hg hz hF, Pi.neg_apply,
    ← mul_assoc, opposite heven j l hz, sub_self]

set_option maxHeartbeats 700000 in
theorem productTests {ι : Type i} {D : WallSpectrum}
    (X : ι → P.normalizedInductionSmooth σ x →ₗ[ℂ] C(SU, ℂ))
    (Y : ι → Q.normalizedInductionSmooth τ y →ₗ[ℂ] C(SU, ℂ))
    (sep : ∀ F V, (∀ j, X j F 1 = X j V 1) → F = V)
    (h : ∀ j, Orbit x y A (X j) (Y j) m g) (h' : ∀ j, Orbit y x B (Y j) (X j) m (-g))
    (heven : Even (m + 1 - (e.val : ℤ)))
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hb : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hA : CurveRegularity A) (hB : CurveRegularity B)
    (hg : Differentiable ℂ g) (hreg : ∃ a, (g a).im ≠ 0)
    (hD : ∀ z, D.density z = inducedPair m.natAbs (g z / 2) * realPair e (g z)) : ProductTests D x A B := by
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
    rw [map_smul, hD, (h j).product (h' j) heven ha hb hA.1 hB.1 hc hd hg hz hF]
  unfold pictureCoefficient
  rw [he, map_smul, map_smul, smul_eq_mul]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
