import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRegularApproach
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitWall

/-! # The split comparison for a regular normalized meromorphic family -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  _root_.MeasureTheory Filter _root_.Topology Set ArchimedeanFactors
  Langlands.Archimedean _root_.InnerProductSpace
open private grade_limit from Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitLine

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {w : WeylLift P P}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ}
  {F : Type*} [RCLike F] {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P)
  {r : ℝ} {x : P.ComplexDual}

theorem pinned_meromorphic (A : GradedFactor) (z : ℂ) :
    MeromorphicAt (fun u => (A.inverseArthur u)⁻¹) z := by
  have h := ((A.eps.entire.comp ((differentiable_const (1 / 2 : ℂ)).add
    differentiable_id)).analyticAt z).meromorphicAt.mul (arthur_meromorphic A z)
  simpa only [Pi.mul_def, Function.comp_def, Pi.add_apply, id_eq,
    WeylLift.Continuation.epsilon_mul_arthur] using h

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace w.domain] [BorelSpace w.domain]
  (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
  {A : GradedFactor} {N : w.MeromorphicFamily σ x}

/-- Regularity at the given parameter and equality with the normalized integral
on the common regular domain, tested in the compact picture. -/
def NormalizedIntegral (hr : 0 < r) (A : GradedFactor) (N : w.MeromorphicFamily σ x) : Prop :=
  N.RegularAt x ∧ ∃ J : w.MeromorphicFamily σ x, J.FromIntegral (p.quotientMeasure μ w) ∧
    N.Agrees (J.scale (P.wallEval_meromorphic (pinned_meromorphic A) (p.wallVector_ne hr)))

private theorem initial (hw : ι sl2Weyl = w.rep) {u : P.ComplexDual} (hu : 0 < (u p.H).re) :
    u ∈ interior {s | Integrable (w.weight s) (p.quotientMeasure μ w)} := by
  apply mem_interior_iff_mem_nhds.mpr
  have h : Continuous (fun t : P.ComplexDual => (t p.H).re) :=
    Complex.continuous_re.comp (P.wallEval p.H).continuous
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hu)] with t ht
  exact p.integrable_weight μ hw ht

/-- Sample the normalized integral on a regular sequence tending to the wall.
Only the assigned normalized operator needs to be regular there. -/
theorem preserves_of_regular (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (hr : 0 < r) (hx : x p.H = 0) (hN : p.NormalizedIntegral μ hr A N)
    (ha : A.dual.L.denominator 1 = A.L.L.denominator 1)
    (coef : ∀ {Ω Ω'}, EntireJacquet (p.cell μ) (p.character ψ) σ ℓ.toLinearMap Ω →
      EntireJacquet (p.cell μ) (p.character ψ) (w.act σ) ℓ.toLinearMap Ω' →
      ∀ (u : P.ComplexDual) (hz : 0 < (u p.H).re), (u p.H).re < 1 →
        ∀ f : P.normalizedInductionSmooth σ u,
          A.gamma (u (p.wallVector r)) * (Ω' (w.parameter u)).val (p.standardOperator μ hw hz hu f) =
            (Ω u).val f) :
    p.PreservesJacquet ψ μ w σ ℓ x (N.op x) := by
  obtain ⟨hreg, J, hj, heq⟩ := hN
  let B := J.scale (P.wallEval_meromorphic (pinned_meromorphic A) (p.wallVector_ne hr))
  have hK : x (p.wallVector r) = 0 := by rw [wallVector, map_smul, hx, smul_zero]
  obtain ⟨ν, t, ht, hb⟩ := N.exists_approach (p.wallVector_ne hr) hK B.isOpen B.dense
  have hbase := ht.base
  subst x
  have hu' := w.act_unitary hu
  obtain ⟨Ω, he, hn⟩ := p.exists_family ψ μ h hP (cuspidal_of_minimal hP) hw hu
    (discreteSeries_of_minimal hP hu hi) (smooth_witness (π := σ) P.zeroLevi hℓ)
  obtain ⟨Ω', he', hn'⟩ := p.exists_family ψ μ h hP (cuspidal_of_minimal hP) hw hu'
    (discreteSeries_of_minimal hP hu' (w.act_irreducible hi))
    (smooth_witness (π := w.act σ) P.zeroLevi hℓ)
  let := P.compactSpace_zeroLeviSubgroup hP
  have : FiniteDimensional ℂ σ.Space :=
    Langlands.Archimedean.finiteDimensional_of_compact_unitary_irreducible σ.action Measure.haar
      σ.continuous_action (fun g v => by
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu g v v, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]) hi
  have : FiniteDimensional ℂ (w.act σ).Space := this
  have ht0 := tendsto_nhds_of_tendsto_nhdsWithin ht.limit
  let M := A.step 1 1 1 one_ne_zero
  refine ⟨Ω, Ω', he, he', hn, hn', WeylLift.MeromorphicFamily.whittaker_of_limit hreg hu
    (fun _ _ _ => inferInstance) (he.finite_line ht.affine hu)
    (he'.finite_line (ht.affine.weyl w) hu') ht.affine.continuous.continuousAt ht0 ht.regular
    (c := M.coefficient * M.normalizer) ((grade_limit A ha).comp ht.limit) ?_⟩
  have hv : Continuous (fun z => (ν z p.H).re) :=
    Complex.continuous_re.comp ((P.wallEval p.H).continuous.comp ht.affine.continuous)
  have hz : (ν 0 p.H).re < 1 := by simp [hx]
  filter_upwards [(hv.continuousAt.tendsto.comp ht0).eventually (gt_mem_nhds hz),
    ht.limit.eventually M.normalizer_ne] with n hn hne F hF
  have hp : 0 < (ν (t n) p.H).re := by
    rw [← p.scale_wallVector hr, map_smul, ht.coord, Complex.real_smul]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      mul_pos hr (ht.positive n)
  have hrj := hj _ (hb n).2 (p.initial μ hw hp)
  have heJ := w.unique_realizes hrj (p.realizes_standard μ hw hp hu)
  have hpic := heq _ ⟨ht.regular n, hb n⟩ F hF
  rw [inPicture_apply, inPicture_apply] at hpic
  have hop := (flatTransport (w.act σ) _ _).injective hpic
  change N.op (ν (t n)) _ = (A.inverseArthur (ν (t n) (p.wallVector r)))⁻¹ •
    J.op (ν (t n)) (flatTransport σ (ν 0) (ν (t n)) F) at hop
  have hm : M.normalizer (t n) = A.inverseArthur (t n) := by
    simp only [M, GradedFactor.normalizer, div_one, Units.val_one, one_mul]
  have hc : M.coefficient (t n) = A.gamma (t n) := by
    simp only [M, GradedFactor.coefficient, div_one, Units.val_one, one_mul]
  rw [ht.coord, ← hm, heJ] at hop
  have heval := coef he he' (ν (t n)) hp hn (flatTransport σ (ν 0) (ν (t n)) F)
  rw [ht.coord] at heval
  dsimp only
  rw [Pi.mul_apply, mul_assoc, hop, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hne, hc]
  exact heval

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean RootFourier

/-- Whittaker preservation for a regular normalized real split family. -/
theorem real_regular {ι : SL2.G ℝ →ₜ* G} (p : SplitRadical ι P)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : RealCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|)
    (hx : x p.H = 0) (hN : p.NormalizedIntegral (realScaledMeasure c hc)
      (r := 1) (by norm_num) ((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc) N) :
    p.PreservesJacquet (realScaledCharacter a) (realScaledMeasure c hc) w σ ℓ x (N.op x) := by
  apply p.preserves_of_regular _ _ h hP hw hu hi hℓ (by norm_num : (0 : ℝ) < 1) hx hN
  · change (realLFactor [.character d.inverse]).denominator 1 =
      (realLFactor [.character d]).denominator 1
    rw [realLFactor_singleton, realLFactor_singleton]
    change (Complex.Gammaℝ (1 + (-d.exponent + (d.parity.val : ℂ))))⁻¹ =
      (Complex.Gammaℝ (1 + (d.exponent + (d.parity.val : ℂ))))⁻¹
    rw [hd, neg_zero]
  · intro Ω Ω' he he' u hz hz' f
    have e := p.real_coefficient hw hu d (by simp [hd]) b a c hc ha he he' hz hz' f
    have heval : u (p.wallVector 1) = u p.H := by
      rw [wallVector, map_smul, Complex.real_smul]
      norm_num
    rw [heval]
    rwa [show u p.H - d.exponent = u p.H by rw [hd, sub_zero]] at e

/-- Whittaker preservation for a regular normalized complex split family. -/
theorem complex_regular {ι : SL2.G ℂ →ₜ* G} (p : SplitRadical ι P)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : ComplexCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℂˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖)
    (hx : x p.H = 0) (hN : p.NormalizedIntegral (complexScaledMeasure c hc)
      (r := 2) (by norm_num) ((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc) N) :
    p.PreservesJacquet (complexScaledCharacter a) (complexScaledMeasure c hc) w σ ℓ x (N.op x) := by
  apply p.preserves_of_regular _ _ h hP hw hu hi hℓ (by norm_num : (0 : ℝ) < 2) hx hN
  · change (complexLFactor [d.inverse]).denominator 1 = (complexLFactor [d]).denominator 1
    rw [complexLFactor_singleton, complexLFactor_singleton]
    change (Complex.Gammaℂ (1 + (-d.exponent + ((-d.weight).natAbs : ℂ) / 2)))⁻¹ =
      (Complex.Gammaℂ (1 + (d.exponent + (d.weight.natAbs : ℂ) / 2)))⁻¹
    rw [hd, neg_zero, Int.natAbs_neg]
  · intro Ω Ω' he he' u hz hz' f
    have e := p.complex_coefficient hw hu d (by simp [hd]) b a c hc ha he he' hz hz' f
    have heval : u (p.wallVector 2) = u p.H / 2 := by
      rw [wallVector, map_smul, Complex.real_smul]
      norm_num; ring
    rw [heval]
    rwa [show u p.H / 2 - d.exponent = u p.H / 2 by rw [hd, sub_zero]] at e

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
