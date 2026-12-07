import Langlands.Group.GL.PositiveIntertwiningSpherical
import Langlands.Representation.NormalizedIntertwining.Archimedean.GLOneCharacterBlock
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningIntegralProduct
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesMeromorphicComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonPresentation
import Langlands.Representation.NormalizedIntertwining.CocycleAnalytic

/-!
# A spherical majorant for real singleton integrals

The positive spherical section with the real parts of the effective
singleton exponents controls absolute convergence.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis MeasureTheory
open Langlands.LocalFactor.Archimedean
open BlockShape Geometric

set_option backward.isDefEq.respectTransparency false

private def trivialCharacter : RealCharacterData where
  character := 1
  parity := 0
  exponent := 0
  character_eq x := by simp

private def trivialBlock : Block ℝ 1 :=
  GLOneBlock.characterBlock (GLOneBlock.isSmoothCharacter_real (fun _ => 1)
    continuous_const rfl (fun _ _ => by simp))

private def sphericalBlocks (n : ℕ) : Blocks ℝ (singletons n) := fun _ => trivialBlock

private theorem trivialCharacter_block : HasRealSingletonCharacter trivialBlock trivialCharacter :=
  ⟨GLOneBlock.characterBlock_apply _, Submodule.mem_span_singleton_self _⟩

variable {n : ℕ}

private def sphericalParameter (s : Fin (singletons n).length → ℂ) :
    Fin (singletons n).length → ℂ :=
  fun i => s i + blockHalfExponent (singletons n).size i

private def sphericalFunction (s : Fin (singletons n).length → ℂ)
    (g : Langlands.GeneralLinear n ℝ) : ℂ :=
  borelFlatWeight.toFun (sphericalParameter s) g

private theorem sphericalFunction_iwasawa (s : Fin (singletons n).length → ℂ)
    (u : (singletons n).unipotentSubgroup ℝ) (m : (singletons n).Levi ℝ)
    (k : unitaryCompact ℝ n) :
    sphericalFunction s (u.val * (singletons n).leviEmbedding ℝ m * k.val) =
      inducingCharacter (singletons n) s m := by
  rw [sphericalFunction, FlatWeight.toFun_iwasawa]
  simp only [FlatSection.leviPower, inducingCharacter, Shahidi.complexPower_apply,
    sphericalParameter]

private theorem sphericalFunction_compact (s : Fin (singletons n).length → ℂ)
    (k : unitaryCompact ℝ n) : sphericalFunction s k.val = 1 :=
  FlatWeight.apply_compact borelFlatWeight (sphericalParameter s) k.2

private theorem sphericalFunction_real (r : Fin (singletons n).length → ℝ)
    (g : Langlands.GeneralLinear n ℝ) :
    sphericalFunction (fun i => (r i : ℂ)) g =
      (Real.exp (∑ i, (r i + blockHalfExponent (singletons n).size i) *
        borelFlatWeight.L i g) : ℂ) := by
  simp only [sphericalFunction, FlatWeight.toFun, sphericalParameter, Complex.ofReal_exp,
    Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul]

private theorem sphericalFunction_abs (r : Fin (singletons n).length → ℝ)
    (g : Langlands.GeneralLinear n ℝ) :
    ‖sphericalFunction (fun i => (r i : ℂ)) g‖ =
      (sphericalFunction (fun i => (r i : ℂ)) g).re := by
  rw [sphericalFunction_real, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

private def sphericalVector (s : Fin (singletons n).length → ℂ) :
    inducedKFinite (sphericalBlocks n) s := by
  refine ⟨sphericalFunction s, mem_inducedKFinite_of_character_covariance
    (fun _ : Fin (singletons n).length => 1) (fun _ => Submodule.mem_span_singleton_self _)
    (FlatWeight.smooth_toFun borelFlatWeight (sphericalParameter s)) ?_ ?_⟩
  · refine ⟨fun u hu g => FlatWeight.apply_mul_left_unipotent borelFlatWeight _ hu g,
      fun m g => ?_⟩
    rw [sphericalFunction, FlatWeight.apply_mul_left_levi]
    simp only [characterInducingMultiplier, MonoidHom.one_apply, Units.val_one, Finset.prod_const_one,
      mul_one, FlatSection.leviPower, inducingCharacter, Shahidi.complexPower_apply,
      sphericalParameter]
    rfl
  · apply (mem_kFiniteVectors_iff _ _ _).mpr
    have hle : Submodule.span ℂ (Set.range fun k : unitaryCompact ℝ n =>
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℝ) k.val (sphericalFunction s)) ≤
        Submodule.span ℂ {sphericalFunction s} := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      change Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℝ) k.val
          (sphericalFunction s) ∈ Submodule.span ℂ {sphericalFunction s}
      have he : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℝ) k.val
          (sphericalFunction s) = sphericalFunction s :=
        funext fun g => FlatWeight.apply_mul_compact borelFlatWeight _ g k.2
      simpa only [he] using Submodule.mem_span_singleton_self (R := ℂ) (sphericalFunction s)
    exact Submodule.finiteDimensional_of_le hle

private def effectiveRealParameter (c : Fin n → RealCharacterData) (s : Fin n → ℂ) :
    Fin n → ℝ :=
  fun i => (s i + (c i).exponent).re

private theorem norm_realSingletonMultiplier (c : Fin n → RealCharacterData) (s : Fin n → ℂ)
    (m : (singletons n).Levi ℝ) :
    ‖characterInducingMultiplier (realSingletonChar c) s m‖ =
      ‖inducingCharacter (singletons n) (fun i => (effectiveRealParameter c s i : ℂ)) m‖ := by
  simp only [characterInducingMultiplier, inducingCharacter, norm_mul, norm_prod,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let x := Matrix.GeneralLinearGroup.det (m i)
  have hx : (x : ℝ) ≠ 0 := Units.ne_zero x
  have hpos : 0 < |(x : ℝ)| := abs_pos.mpr hx
  have hdet : ((normalizedDeterminantAbs ℝ 1 (m i) : ℝ≥0) : ℝ) = |(x : ℝ)| := by
    change ((normalizedAbsUnits ℝ x : ℝ≥0) : ℝ) = _
    simp [Real.norm_eq_abs]
  have hsign : ‖(((x : ℝ) / |(x : ℝ)| : ℝ) : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_abs, div_self hpos.ne']
  rw [hdet]
  change ‖((|(x : ℝ)| : ℝ) : ℂ) ^ _‖ * ‖((c i).character x : ℂ)‖ =
    ‖((|(x : ℝ)| : ℝ) : ℂ) ^ _‖
  rw [(c i).character_eq, norm_mul, norm_pow, hsign, one_pow, one_mul]
  simp only [Complex.norm_cpow_eq_rpow_re_of_pos hpos, ← Real.rpow_add hpos,
    Complex.add_re, Complex.ofReal_re, effectiveRealParameter]
  congr 1
  ring

private theorem exists_norm_le_spherical {π : Blocks ℝ (singletons n)}
    {c : Fin n → RealCharacterData} (hπ : ∀ i, HasRealSingletonCharacter (π i) (c i))
    {s : Fin n → ℂ} (f : inducedKFinite π s) :
    ∃ M : ℝ, ∀ g : Langlands.GeneralLinear n ℝ,
      ‖f.val g‖ ≤ M * (sphericalFunction (fun i => (effectiveRealParameter c s i : ℂ)) g).re := by
  obtain ⟨M, hM⟩ := (isCompact_unitaryCompact_set ℝ n).exists_bound_of_continuousOn
    (f := f.val) f.2.1.1.continuous.continuousOn
  refine ⟨M, fun g => ?_⟩
  obtain ⟨u, m, k, rfl⟩ := exists_unipotent_mul_levi_mul_compact (B := singletons n) g
  have hU : ∀ u ∈ (singletons n).unipotentSubgroup ℝ, ∀ g, f.val (u * g) = f.val g :=
    (f.2.1.2 []).1
  rw [← sphericalFunction_abs, sphericalFunction_iwasawa, mul_assoc u.val, hU _ u.2,
    inducedKFinite_character_covariance (χ := realSingletonChar c) (fun i => (hπ i).1),
    norm_mul, norm_realSingletonMultiplier, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM k.val k.2) (norm_nonneg _)

private def sphericalKernel (w : Equiv.Perm (Fin n)) (r : Fin n → ℝ)
    (g : Langlands.GeneralLinear n ℝ) (x : InversionCoordinates (singletons n) w → ℝ) : ℂ :=
  sphericalFunction (fun i => (r i : ℂ))
    ((weylRepresentative ℝ (singletons n) w)⁻¹ * inversionRadical ℝ (singletons n) w x * g)

private theorem integrable_sphericalKernel_adjacent (μ : AdditiveHaarMeasure ℝ)
    {i j : Fin n} (hij : (j : ℕ) = (i : ℕ) + 1) (r : Fin n → ℝ) (hr : r j < r i) :
    let v := adjacentPerm i j
    ∃ C : ℝ, ∀ g : Langlands.GeneralLinear n ℝ,
      Integrable (sphericalKernel (n := n) v r g) (Measure.pi fun _ => μ.measure) ∧
      (∫ x, ‖sphericalKernel (n := n) v r g x‖ ∂(Measure.pi fun _ => μ.measure)) =
        C * (sphericalFunction (fun a => (r (v⁻¹ a) : ℂ)) g).re := by
  intro v
  let t : Fin n → ℂ := fun a => (r a : ℂ)
  let d : Fin n → RealCharacterData := fun _ => trivialCharacter
  have hχ : ∀ a (f : (sphericalBlocks n a).KFinite) g,
      f.val g = (realSingletonChar d a g : ℂ) * f.val 1 :=
    fun _ => trivialCharacter_block.1
  have hχmem : ∀ a, (fun g => (realSingletonChar d a g : ℂ)) ∈ (sphericalBlocks n a).space :=
    fun _ => trivialCharacter_block.2
  have ht : 0 < (t i - t j + (d i).exponent - (d j).exponent).re := by
    simpa [t, d, trivialCharacter] using sub_pos.mpr hr
  obtain ⟨A, hA⟩ := exists_adjacentIntertwining (π := sphericalBlocks n) (s := t)
    hij (realSingletonChar d) hχ hχmem μ (real_integral_comp_mul μ)
    (real_adjacent_dominated d hχ hij μ ht)
  let f := A.val (sphericalVector t)
  have hvalue (g : Langlands.GeneralLinear n ℝ) :
      (∫ x, sphericalKernel (n := n) v r g x ∂(Measure.pi fun _ => μ.measure)) = f.val g :=
    (hA (sphericalVector t) g).2
  have hcompact (k : unitaryCompact ℝ n) : f.val k.val = f.val 1 := by
    rw [← hvalue k.val, ← hvalue 1]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    unfold sphericalKernel
    rw [mul_one]
    exact FlatWeight.apply_mul_compact borelFlatWeight _ _ k.2
  have hcov (m : (singletons n).Levi ℝ) (g : Langlands.GeneralLinear n ℝ) :
      f.val ((singletons n).leviEmbedding ℝ m * g) =
        inducingCharacter (singletons n) (permutedParameter v t) m * f.val g := by
    rw [inducedKFinite_character_covariance
      (χ := fun a => realSingletonChar d (v⁻¹ a)) (fun a => hχ (v⁻¹ a))]
    simp [characterInducingMultiplier, realSingletonChar, d, trivialCharacter, v]
  have hspherical (g : Langlands.GeneralLinear n ℝ) :
      f.val g = sphericalFunction (fun a => (r (v⁻¹ a) : ℂ)) g * f.val 1 := by
    obtain ⟨u, m, k, rfl⟩ := exists_unipotent_mul_levi_mul_compact (B := singletons n) g
    have hU : ∀ u ∈ (singletons n).unipotentSubgroup ℝ, ∀ g, f.val (u * g) = f.val g :=
      (f.2.1.2 []).1
    rw [sphericalFunction_iwasawa, mul_assoc u.val, hU _ u.2, hcov, hcompact]
    rfl
  refine ⟨(f.val 1).re, fun g => ?_⟩
  have hint : Integrable (sphericalKernel (n := n) v r g) (Measure.pi fun _ => μ.measure) :=
    (hA (sphericalVector t) g).1
  refine ⟨hint, ?_⟩
  calc
    _ = ∫ x, (sphericalKernel (n := n) v r g x).re ∂(Measure.pi fun _ => μ.measure) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => sphericalFunction_abs r _
    _ = (∫ x, sphericalKernel (n := n) v r g x ∂(Measure.pi fun _ => μ.measure)).re :=
      integral_re hint
    _ = _ := by
      rw [hvalue, hspherical g, sphericalFunction_real]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]

private theorem inversionDifferences_of_mul (u v : Equiv.Perm (Fin n))
    (hlen : permutationInversionCount n (u * v) =
      permutationInversionCount n u + permutationInversionCount n v)
    (r : Fin n → ℝ) (C : ℝ)
    (hr : ∀ p ∈ permutationInversions n (u * v), C < r p.1 - r p.2) :
    (∀ p ∈ permutationInversions n v, C < r p.1 - r p.2) ∧
      ∀ p ∈ permutationInversions n u, C < r (v⁻¹ p.1) - r (v⁻¹ p.2) := by
  have hs := (permutationInversions_mul_of_length_additive u v hlen).1
  constructor
  · intro p hp
    apply hr p
    rw [hs]
    exact Finset.mem_union.mpr (Or.inl hp)
  · intro p hp
    apply hr (v⁻¹ p.1, v⁻¹ p.2)
    rw [hs]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨p, hp, rfl⟩))

private theorem integrable_sphericalKernel (μ : AdditiveHaarMeasure ℝ)
    (w : Equiv.Perm (Fin n)) (r : Fin n → ℝ)
    (hr : ∀ p ∈ permutationInversions n w, r p.2 < r p.1)
    (g : Langlands.GeneralLinear n ℝ) :
    Integrable (sphericalKernel (n := n) w r g) (Measure.pi fun _ => μ.measure) := by
  classical
  generalize hm : permutationInversionCount n w = m
  induction m using Nat.strong_induction_on generalizing w r g with
  | h m ih =>
    by_cases hw : w = 1
    · subst w
      obtain ⟨P, ⟨c, hP⟩, _⟩ := exists_identity_unnormalized μ (sphericalBlocks n)
      exact ((hP (fun i => (r i : ℂ)) (by simp [permutationInversions_one])).2
        (sphericalVector _) g).1
    obtain ⟨i, j, hij, hd⟩ := Langlands.GeneralLinear.PositiveSpherical.exists_adjacent_descent hw
    let v := adjacentPerm i j
    let u := w * v
    have huv : u * v = w := by simp [u, v, adjacentPerm, mul_assoc]
    have hdec : permutationInversionCount n u + 1 = permutationInversionCount n w :=
      permutationInversionCount_mul_simpleReflection hij.symm hd
    have hlen : permutationInversionCount n (u * v) =
        permutationInversionCount n u + permutationInversionCount n v := by
      rw [huv, show permutationInversionCount n v = 1 from
        permutationInversionCount_simpleReflection hij.symm, hdec]
    have hlt : permutationInversionCount n u < m := by omega
    have hsplit := inversionDifferences_of_mul u v hlen r 0
      (fun p hp => sub_pos.mpr (hr p (huv ▸ hp)))
    obtain ⟨C, hC⟩ := integrable_sphericalKernel_adjacent μ hij r
      (sub_pos.mp (hsplit.1 (i, j) (mem_permutationInversions_adjacentPerm hij)))
    have htail := ih _ hlt u (fun a => r (v⁻¹ a))
      (fun p hp => sub_pos.mp (hsplit.2 p hp)) g rfl
    let t : Fin n → ℂ := fun a => (r a : ℂ)
    have hcont : Continuous (sphericalFunction t) := (sphericalVector t).2.1.1.continuous
    rw [← huv]
    apply (inversionIntegral_mul (B := singletons n) hlen μ.measure _ hcont g).1.mpr
    let radical (y : InversionCoordinates (singletons n) u → ℝ) :=
      (weylRepresentative ℝ (singletons n) u)⁻¹ * inversionRadical ℝ (singletons n) u y * g
    let kernel (z : (InversionCoordinates (singletons n) v → ℝ) ×
        (InversionCoordinates (singletons n) u → ℝ)) :=
      sphericalKernel (n := n) v r (radical z.2) z.1
    change Integrable kernel ((Measure.pi fun _ => μ.measure).prod (Measure.pi fun _ => μ.measure))
    have hkernel : Continuous kernel :=
      hcont.comp (((continuous_const.mul
        ((continuous_inversionRadical (singletons n) v).comp continuous_fst))).mul
          (((continuous_const.mul (continuous_inversionRadical (singletons n) u)).mul
            continuous_const).comp continuous_snd))
    apply (integrable_prod_iff' hkernel.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall fun y => (hC (radical y)).1, ?_⟩
    exact (htail.re.const_mul C).congr (Filter.Eventually.of_forall fun y => (hC (radical y)).2.symm)

/-- Every real singleton vector has an absolutely convergent inversion integral
when the real parts of its effective exponents decrease across the inversions. -/
theorem integrable_realSingleton_inversion (μ : AdditiveHaarMeasure ℝ)
    {π : Blocks ℝ (singletons n)} {c : Fin n → RealCharacterData}
    (hπ : ∀ i, HasRealSingletonCharacter (π i) (c i)) (w : Equiv.Perm (Fin n)) {s : Fin n → ℂ}
    (hs : ∀ p ∈ permutationInversions n w, (s p.2 + (c p.2).exponent).re <
      (s p.1 + (c p.1).exponent).re)
    (f : inducedKFinite π s) (g : Langlands.GeneralLinear n ℝ) :
    Integrable (fun x : InversionCoordinates (singletons n) w → ℝ =>
      f.val ((weylRepresentative ℝ (singletons n) w)⁻¹ *
        inversionRadical ℝ (singletons n) w x * g)) (Measure.pi fun _ => μ.measure) := by
  obtain ⟨M, hM⟩ := exists_norm_le_spherical hπ f
  have hint := integrable_sphericalKernel μ w (effectiveRealParameter c s) hs g
  apply (hint.re.const_mul M).mono'
  · exact (f.2.1.1.continuous.comp ((continuous_const.mul
      (continuous_inversionRadical (singletons n) w)).mul continuous_const)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => hM _

/-- On real singleton inductions, length-additive products of presentations
compose with the product of their entire denominators. -/
theorem realSingletonPresentationComposition (μ : AdditiveHaarMeasure ℝ) (n : ℕ) :
    SingletonPresentationComposition μ n HasRealSingletonCharacter := by
  intro π c hπ u v hlen P Q hP hQ
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  let D : ℝ := ∑ i, |(c i).exponent.re|
  have hD (i : Fin n) : |(c i).exponent.re| ≤ D :=
    Finset.single_le_sum (f := fun i => |(c i).exponent.re|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  let cutoff := max (max a b) (2 * D)
  let C := fun s : Fin n → ℂ =>
    ∀ p ∈ permutationInversions n (u * v), cutoff < (s p.1 - s p.2).re
  let θ := permutedParameter (B := singletons n) v
  have hsplit (s : Fin n → ℂ) (hs : C s) :
      (∀ p ∈ permutationInversions n v, a < (s p.1 - s p.2).re) ∧
      (∀ p ∈ permutationInversions n u, b < (θ s p.1 - θ s p.2).re) := by
    have h := inversionDifferences_of_mul u v hlen (fun i => (s i).re) cutoff
      (fun p hp => by simpa only [Complex.sub_re] using hs p hp)
    exact ⟨fun p hp => (le_max_left a b).trans_lt ((le_max_left _ _).trans_lt
      (by simpa only [Complex.sub_re] using h.1 p hp)),
      fun p hp => (le_max_right a b).trans_lt ((le_max_left _ _).trans_lt
        (by simpa only [θ, permutedParameter, Complex.sub_re] using h.2 p hp))⟩
  obtain ⟨s₀, hs₀⟩ := convergenceRegion_nonempty n cutoff
  have hs₀' : C s₀ := fun p hp => hs₀ _ _ ((mem_permutationInversions_iff n _ _).mp hp).1
  have hs₀P := (ha s₀ ((hsplit s₀ hs₀').1)).1
  have hs₀Q := (hb (θ s₀) ((hsplit s₀ hs₀').2)).1
  have hθ : Differentiable ℂ θ := differentiable_pi.mpr fun i => differentiable_apply _
  let Q' : MeromorphicFamily (permutedBlocks v π) (permutedBlocks (u * v) π)
      θ (permutedParameter (u * v)) := {
    den := Q.den ∘ θ
    den_differentiable := Q.den_differentiable.comp hθ
    den_ne_zero := ⟨s₀, hs₀Q⟩
    chartNumerator := Q.chartNumerator ∘ θ
    chartNumerator_differentiable φ k m := (Q.chartNumerator_differentiable φ k m).comp hθ
    num s := Q.num (θ s)
    chart s f := Q.chart (θ s) f }
  obtain ⟨R, hRden, hRnum⟩ := exists_meromorphicFamily_comp borelFlatWeight
    (realSingletonChar c) (fun i => realSingletonChar c (v⁻¹ i))
    (fun i => (hπ i).1) (fun i => (hπ i).2) (fun i => (hπ (v⁻¹ i)).1)
    P Q' ⟨s₀, hs₀P, hs₀Q⟩
  refine ⟨R, ⟨cutoff, fun s hs => ?_⟩, hRden⟩
  have hPs := ha s (hsplit s hs).1
  have hQs := hb (θ s) (hsplit s hs).2
  refine ⟨?_, ?_⟩
  · change R.den s ≠ 0
    rw [hRden]
    exact mul_ne_zero hQs.1 hPs.1
  intro f g
  have heff (p : Fin n × Fin n) (hp : p ∈ permutationInversions n (u * v)) :
      (s p.2 + (c p.2).exponent).re < (s p.1 + (c p.1).exponent).re := by
    have hh := (le_max_right (max a b) (2 * D)).trans_lt (hs p hp)
    simp only [Complex.add_re, Complex.sub_re] at hh ⊢
    linarith [(le_abs_self _).trans (hD p.2), (neg_abs_le _).trans' (neg_le_neg (hD p.1))]
  have hint := integrable_realSingleton_inversion μ hπ (u * v) heff f g
  refine ⟨hint, ?_⟩
  have hF := (inversionIntegral_mul (B := singletons n) hlen μ.measure f.val f.2.1.1.continuous g).2
    hint
  rw [hF]
  simp_rw [fun y => (hPs.2 f
    ((weylRepresentative ℝ (permutedShape (singletons n) v) u)⁻¹ *
      inversionRadical ℝ (permutedShape (singletons n) v) u y * g)).2]
  refine (hQs.2 ((P.value s).val f) g).2.trans ?_
  simp only [MeromorphicFamily.value, Submodule.coe_smul, LinearMap.smul_apply, map_smul,
    hRnum, hRden, LinearMap.comp_apply, Pi.smul_apply, smul_eq_mul, Q', Function.comp_apply,
    mul_inv_rev, mul_assoc]
  rfl

end Langlands.NormalizedIntertwining.Archimedean
