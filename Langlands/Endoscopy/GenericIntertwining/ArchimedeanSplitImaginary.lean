import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOffsetApproach
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitRegular
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRegularGallery

/-! # The split Whittaker comparison at imaginary wall coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

namespace GradedFactor

variable (A : GradedFactor) (y : ℂ)
  (hp : A.L.L.denominator (1 + y) ≠ 0) (hm : A.dual.L.denominator (1 - y) ≠ 0)

/-- Recenter the grade at `y`, shifting the dual in the opposite direction. -/
def shift : GradedFactor where
  L := ⟨A.L.L.shift y, hp⟩
  dual := ⟨A.dual.L.shift (-y), hm⟩
  eps := ⟨fun z => A.eps.val (z + y), A.eps.entire.comp (differentiable_id.add_const y)⟩

/-- Ratio of the dual L-value at `1 - y` to the original L-value at `1 + y`. -/
def ratioAt : ℂ := A.L.L.denominator (1 + y) / A.dual.L.denominator (1 - y)

theorem ratioAt_zero : A.ratioAt 0 = (A.ratio : ℂ) := by
  rw [ratioAt, add_zero, sub_zero, ratio, Units.val_div_eq_div_val]
  change _ = (A.dual.L.denominator 1)⁻¹ / (A.L.L.denominator 1)⁻¹
  simp [div_eq_mul_inv, mul_comm]

theorem ratio_shift : ((A.shift y hp hm).ratio : ℂ) = A.ratioAt y := by
  rw [← ratioAt_zero, ratioAt, add_zero, sub_zero]
  rfl

theorem gamma_shift (z : ℂ) : (A.shift y hp hm).gamma z = A.gamma (z + y) := by
  change (A.eps.val (z + y) : ℂ) * A.L.L.denominator (z + y) /
    A.dual.L.denominator (1 - z + -y) = _
  rw [show 1 - z + -y = 1 - (z + y) by ring]
  rfl

theorem inverseArthur_shift (z : ℂ) :
    (A.shift y hp hm).inverseArthur z = A.inverseArthur (z + y) := by
  change A.L.L.denominator (1 + z + y) /
    ((A.eps.val (z + y) : ℂ) * A.L.L.denominator (z + y)) = _
  rw [add_assoc]
  rfl

end GradedFactor

namespace SmoothModel.SplitRadical

open private initial from Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitRegular
open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  _root_.MeasureTheory Filter _root_.Topology Set ArchimedeanFactors
  Langlands.Archimedean _root_.InnerProductSpace

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {w : WeylLift P P}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ}
  {F : Type*} [RCLike F] {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P)
  {r : ℝ} {x : P.ComplexDual}

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace w.domain] [BorelSpace w.domain]
  (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
  {A : GradedFactor} {N : w.MeromorphicFamily σ x}

omit [BorelSpace F] [MeasurableSpace G] [BorelSpace G] [BorelSpace w.domain] in
/-- A normalization regular along the imaginary axis supplies the regularity
and compact-picture equality needed at a single imaginary point. -/
theorem normalizedIntegral_of_normalizedBy (hr : 0 < r) (hx : ∀ X, (x X).re = 0)
    {J : w.MeromorphicFamily σ x} (hJ : J.FromIntegral (p.quotientMeasure μ w))
    (hN : N.NormalizedBy J (P.wallEval_meromorphic (pinned_meromorphic A) (p.wallVector_ne hr))) :
    p.NormalizedIntegral μ hr A N :=
  ⟨hN.regular.at_imaginary hx, J, hJ, hN.agrees⟩

/-- Specialize at an imaginary wall coordinate. The single grade contributes
its shifted ratio to the Whittaker equation. -/
theorem preserves_at_imaginary (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (hr : 0 < r) (hx : (x p.H).re = 0) (hN : p.NormalizedIntegral μ hr A N)
    (hp : ∀ {s : ℂ}, 0 < s.re → A.L.L.denominator s ≠ 0)
    (hm : ∀ {s : ℂ}, 0 < s.re → A.dual.L.denominator s ≠ 0)
    (coef : ∀ {Ω Ω'}, EntireJacquet (p.cell μ) (p.character ψ) σ ℓ.toLinearMap Ω →
      EntireJacquet (p.cell μ) (p.character ψ) (w.act σ) ℓ.toLinearMap Ω' →
      ∀ (u : P.ComplexDual) (hz : 0 < (u p.H).re), (u p.H).re < 1 →
        ∀ f : P.normalizedInductionSmooth σ u,
          A.gamma (u (p.wallVector r)) * (Ω' (w.parameter u)).val (p.standardOperator μ hw hz hu f) =
            (Ω u).val f) :
    p.PreservesJacquet ψ μ w σ ℓ x (A.ratioAt (x (p.wallVector r)) • N.op x) := by
  obtain ⟨hreg, J, hj, heq⟩ := hN
  let B := J.scale (P.wallEval_meromorphic (pinned_meromorphic A) (p.wallVector_ne hr))
  have hK : (x (p.wallVector r)).re = 0 := by
    rw [wallVector, map_smul, Complex.real_smul]
    simp [Complex.mul_re, hx]
  obtain ⟨ν, t, ht, hb⟩ := N.exists_offset (p.wallVector_ne hr) B.isOpen B.dense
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
  let y := ν 0 (p.wallVector r)
  have hp' : A.L.L.denominator (1 + y) ≠ 0 := hp (by simp [y, hK])
  have hm' : A.dual.L.denominator (1 - y) ≠ 0 := hm (by simp [y, hK])
  let T := A.shift y hp' hm'
  let M := T.step 1 1 1 one_ne_zero
  have hl : Tendsto (M.coefficient * M.normalizer) (𝓝[≠] 0) (𝓝 (T.ratio : ℂ)) := by
    rw [← T.ratio_step 1 1 1 one_ne_zero]
    exact M.product_limit
  rw [← A.ratio_shift y hp' hm']
  refine ⟨Ω, Ω', he, he', hn, hn', WeylLift.MeromorphicFamily.whittaker_at_ratio hreg hu
    (fun _ _ _ => inferInstance) (he.finite_line ht.affine hu)
    (he'.finite_line (ht.affine.weyl w) hu') ht.affine.continuous.continuousAt ht0 ht.regular
    (c := M.coefficient * M.normalizer) (hl.comp ht.limit) ?_⟩
  have hv : Continuous (fun z => (ν z p.H).re) :=
    Complex.continuous_re.comp ((P.wallEval p.H).continuous.comp ht.affine.continuous)
  have hz : (ν 0 p.H).re < 1 := by simp [hx]
  filter_upwards [(hv.continuousAt.tendsto.comp ht0).eventually (gt_mem_nhds hz),
    ht.limit.eventually M.normalizer_ne] with n hn hne F hF
  have hp : 0 < (ν (t n) p.H).re := by
    rw [← p.scale_wallVector hr, map_smul, ht.coord, Complex.real_smul]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, hK,
      add_zero, zero_mul, sub_zero] using mul_pos hr (ht.positive n)
  have hrj := hj _ (hb n).2 (initial p μ hw hp)
  have heJ := w.unique_realizes hrj (p.realizes_standard μ hw hp hu)
  have hpic := heq _ ⟨ht.regular n, hb n⟩ F hF
  rw [inPicture_apply, inPicture_apply] at hpic
  have hop := (flatTransport (w.act σ) _ _).injective hpic
  change N.op (ν (t n)) _ = (A.inverseArthur (ν (t n) (p.wallVector r)))⁻¹ •
    J.op (ν (t n)) (flatTransport σ (ν 0) (ν (t n)) F) at hop
  have hmz : M.normalizer (t n) = A.inverseArthur (t n + y) := by
    simp only [M, T, GradedFactor.normalizer, div_one, Units.val_one, one_mul,
      GradedFactor.inverseArthur_shift]
  have hc : M.coefficient (t n) = A.gamma (t n + y) := by
    simp only [M, T, GradedFactor.coefficient, div_one, Units.val_one, one_mul,
      GradedFactor.gamma_shift]
  rw [ht.coord, ← hmz, heJ] at hop
  have heval := coef he he' (ν (t n)) hp hn (flatTransport σ (ν 0) (ν (t n)) F)
  rw [ht.coord] at heval
  dsimp only
  rw [Pi.mul_apply, mul_assoc, hop, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hne, hc]
  exact heval

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean RootFourier


/-- The real split identity with the L-value correction at an imaginary parameter. -/
theorem real_imaginary {ι : SL2.G ℝ →ₜ* G} (p : SplitRadical ι P)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : RealCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|)
    (hx : (x p.H).re = 0) (hN : p.NormalizedIntegral (realScaledMeasure c hc)
      (r := 1) (by norm_num) ((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc) N) :
    p.PreservesJacquet (realScaledCharacter a) (realScaledMeasure c hc) w σ ℓ x
      (((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc).ratioAt
        (x (p.wallVector 1)) • N.op x) := by
  apply p.preserves_at_imaginary _ _ h hP hw hu hi hℓ (by norm_num : (0 : ℝ) < 1) hx hN
  · exact (RealBlocks.singleCharacter d (by simp [hd])).regular
  · exact (RealBlocks.singleCharacter d (by simp [hd])).dual.regular
  · intro Ω Ω' he he' u hz hz' f
    have e := p.real_coefficient hw hu d (by simp [hd]) b a c hc ha he he' hz hz' f
    have heval : u (p.wallVector 1) = u p.H := by
      rw [wallVector, map_smul, Complex.real_smul]
      norm_num
    rw [heval]
    rwa [show u p.H - d.exponent = u p.H by rw [hd, sub_zero]] at e

/-- The complex split identity with the L-value correction at an imaginary parameter. -/
theorem complex_imaginary {ι : SL2.G ℂ →ₜ* G} (p : SplitRadical ι P)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : ComplexCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℂˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖)
    (hx : (x p.H).re = 0) (hN : p.NormalizedIntegral (complexScaledMeasure c hc)
      (r := 2) (by norm_num) ((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc) N) :
    p.PreservesJacquet (complexScaledCharacter a) (complexScaledMeasure c hc) w σ ℓ x
      (((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc).ratioAt
        (x (p.wallVector 2)) • N.op x) := by
  apply p.preserves_at_imaginary _ _ h hP hw hu hi hℓ (by norm_num : (0 : ℝ) < 2) hx hN
  · exact (ComplexBlocks.singleCharacter d (by simp [hd])).regular
  · exact (ComplexBlocks.singleCharacter d (by simp [hd])).dual.regular
  · intro Ω Ω' he he' u hz hz' f
    have e := p.complex_coefficient hw hu d (by simp [hd]) b a c hc ha he he' hz hz' f
    have heval : u (p.wallVector 2) = u p.H / 2 := by
      rw [wallVector, map_smul, Complex.real_smul]
      norm_num; ring
    rw [heval]
    rwa [show u p.H / 2 - d.exponent = u p.H / 2 by rw [hd, sub_zero]] at e

end SmoothModel.SplitRadical

end Langlands.Endoscopy.GenericIntertwining
