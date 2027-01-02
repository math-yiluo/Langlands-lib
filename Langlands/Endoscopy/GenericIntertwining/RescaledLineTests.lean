import Langlands.Endoscopy.GenericIntertwining.AdjointTests
import Langlands.Representation.Plancherel.StandardIntertwiningMeasure

/-! # Changing measures in the compact adjoint tests -/

noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal InnerProductSpace ComplexConjugate

namespace Langlands.Endoscopy.GenericIntertwining

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M K : Subgroup G} {P Q : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace SameLeviFamily

/-- Independent nonnegative, parameter-independent multipliers on ordered entries. -/
def rescale (c : LeviParabolic M → LeviParabolic M → ℝ≥0)
    {π : Representation ℂ M V} (J : SameLeviFamily M π) : SameLeviFamily M π :=
  fun P Q => ((c P Q : ℝ) : ℂ) • J P Q

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {π : Λ → Representation ℂ M V} {S : Set (LeviParabolic M)}
    {J : ∀ s, SameLeviFamily M (π s)}

theorem MeromorphicOn.rescale (h : MeromorphicOn K S π J)
    (c : LeviParabolic M → LeviParabolic M → ℝ≥0) :
    MeromorphicOn K S π (fun s => rescale c (J s)) := by
  intro P hp Q hq
  obtain ⟨D, hD, hd, he⟩ := h P hp Q hq
  refine ⟨D, hD, hd, ?_⟩
  intro f hf
  obtain ⟨n, a, v, ha, hv, ht⟩ := he f hf
  let b : ℂ := (c P Q : ℝ)
  refine ⟨n, fun i s => b * a i s, v, fun i => analyticOnNhd_const.mul (ha i), hv, ?_⟩
  intro s hs
  change D s • b • J s P Q (f s) = _
  rw [smul_comm, ht s hs, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm

omit [NormedSpace ℂ Λ] in
theorem RealizesOn.rescale
    [∀ R T : LeviParabolic M, MeasurableSpace (WeylQuotient R.N T.N 1)]
    {ξ : ∀ R T : LeviParabolic M, Measure (WeylQuotient R.N T.N 1)}
    (h : RealizesOn S π ξ J) (c : LeviParabolic M → LeviParabolic M → ℝ≥0) :
    RealizesOn S π (fun P Q => c P Q • ξ P Q) (fun s => rescale c (J s)) := by
  intro P hp Q hq
  obtain ⟨U, hU, hn, he⟩ := h P hp Q hq
  refine ⟨U, hU, hn, ?_⟩
  intro s hs f x
  obtain ⟨F, hF, ht⟩ := he s hs f x
  exact ⟨F, hF, ht.smul_measure_nnreal (c P Q)⟩

end SameLeviFamily

namespace CompactTesting
variable {U : Type*} [AddCommGroup U] [Module ℂ U]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Scaling the embedding by the positive square root multiplies the
induced Hermitian form by the scale. -/
def scaleTest (a : ℝ≥0) (j : V →ₗ[ℂ] F) : V →ₗ[ℂ] F :=
  ((Real.sqrt a : ℝ) : ℂ) • j

theorem scaleTest.inner (a : ℝ≥0) (j : V →ₗ[ℂ] F) (x y : V) :
    ⟪scaleTest a j x, scaleTest a j y⟫_ℂ = ((a : ℝ) : ℂ) * ⟪j x, j y⟫_ℂ := by
  simp only [scaleTest, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt a.coe_nonneg]

theorem scaleTest.injective {a : ℝ≥0} (ha : 0 < a) {j : V →ₗ[ℂ] F} (hj : Function.Injective j) :
    Function.Injective (scaleTest a j) := by
  have hn : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (show 0 < (a : ℝ) from ha)).ne'
  exact fun _ _ he => hj (smul_right_injective _ hn he)

theorem AdjointTests.unscale {i : U →ₗ[ℂ] E} {j : V →ₗ[ℂ] F}
    {A A' : ℂ → U →ₗ[ℂ] V} {B B' : ℂ → V →ₗ[ℂ] U} {r t : ℂ → ℂ}
    (h : AdjointTests i j A' B' r t) (a b : ℝ≥0)
    (ha : ∀ z x, A' z x = ((a : ℝ) : ℂ) • A z x)
    (hb : ∀ z y, B' z y = ((b : ℝ) : ℂ) • B z y) :
    AdjointTests (scaleTest b i) (scaleTest a j) A B r t := by
  refine h.mono fun z hz => ⟨hz.1, ?_⟩
  intro x y
  rw [scaleTest.inner, scaleTest.inner]
  simpa only [ha, hb, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    using hz.2 x y

end CompactTesting

theorem LeviParabolic.FlatPicture.operator_rescale
    {π : ℂ → Representation ℂ M V} (X : P.FlatPicture K π) (Y : Q.FlatPicture K π)
    (J : ∀ s, SameLeviFamily M (π s)) (c : LeviParabolic M → LeviParabolic M → ℝ≥0)
    (z : ℂ) (x : P.toParabolic.sections (π 0)) :
    X.operator Y (fun s => SameLeviFamily.rescale c (J s) P Q) z x =
      ((c P Q : ℝ) : ℂ) • X.operator Y (fun s => J s P Q) z x :=
  map_smul (Y.fiber z).symm _ _

end Langlands.Endoscopy.GenericIntertwining
