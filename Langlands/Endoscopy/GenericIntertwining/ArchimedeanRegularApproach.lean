import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntireLine
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRegularProduct
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallParameter

/-! # Approaching a regular value through a chamber -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.MeromorphicFamily

open Langlands.RealReductive Langlands.Archimedean Filter Set
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {H : P.splitPart} {x : P.ComplexDual} {ν : ℂ → P.ComplexDual} {t : ℕ → ℂ}
  {U : Subgroup G} {χ : U →* ℂˣ}

/-- Approach the wall on a single affine line inside the regular domain at the
sample points. The domain need not contain the base point. -/
structure Approach (A : w.MeromorphicFamily σ x) (H : P.splitPart)
    (ν : ℂ → P.ComplexDual) (t : ℕ → ℂ) : Prop where
  affine : ParameterLine ν
  base : ν 0 = x
  coord : ∀ z, ν z H = z
  positive : ∀ n, 0 < (t n).re
  limit : Tendsto t atTop (𝓝[≠] 0)
  regular : ∀ n, ν (t n) ∈ A.regular

/-- Baire's theorem allows all the prescribed scales to work for the same direction. -/
theorem exists_approach (A : w.MeromorphicFamily σ x) (hH : H ≠ 0) (hx : x H = 0)
    {D : Set P.ComplexDual} (hoD : IsOpen D) (hdD : Dense D) :
    ∃ ν t, A.Approach H ν t ∧ ∀ n, ν (t n) ∈ D := by
  let : FiniteDimensional ℂ P.ComplexDual :=
    (ParabolicPair.ComplexDual.coordinates P).symm.finiteDimensional
  let : CompleteSpace P.ComplexDual := FiniteDimensional.complete ℂ _
  let b (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hb (n : ℕ) : 0 < b n := by unfold b; positivity
  have hn (n : ℕ) : (b n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb n).ne'
  let f (n : ℕ) (d : P.ComplexDual) := x + (b n : ℂ) • d
  have hf (n : ℕ) : IsOpenMap (f n) :=
    (Homeomorph.addLeft x).isOpenMap.comp (isOpenMap_smul₀ (hn n))
  have hd : Dense (⋂ n, f n ⁻¹' (A.regular ∩ D)) := dense_iInter_of_isOpen
    (fun n => (A.isOpen.inter hoD).preimage (show Continuous (f n) by unfold f; fun_prop))
    (fun n => (A.dense.inter_of_isOpen_right hdD hoD).preimage (hf n))
  have ho : IsOpen {d : P.ComplexDual | 0 < (d H).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (P.wallEval H).continuous)
  obtain ⟨d, hd, hpos⟩ := hd.exists_mem_open ho ⟨P.wallDirection H, by
    change 0 < (P.wallEval H _).re
    rw [P.wallEval_direction hH]; norm_num⟩
  change 0 < (d H).re at hpos
  have hne : d H ≠ 0 := fun e => by simp [e] at hpos
  let t (n : ℕ) := (b n : ℂ) * d H
  have ht (n : ℕ) : 0 < (t n).re := by
    simp only [t, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (hb n) hpos
  have hreg (n : ℕ) : x + t n • ((d H)⁻¹ • d) ∈ A.regular ∩ D := by
    have he : t n * (d H)⁻¹ = (b n : ℂ) := by
      unfold t
      rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [smul_smul, he]
    exact mem_iInter.mp hd n
  refine ⟨fun z => x + z • ((d H)⁻¹ • d), t, ⟨⟨x, _, rfl⟩, by simp, ?_, ht, ?_,
    fun n => (hreg n).1⟩, fun n => (hreg n).2⟩
  · intro z
    change x H + z * ((d H)⁻¹ * d H) = z
    rw [hx, inv_mul_cancel₀ hne, mul_one, zero_add]
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun n => mul_ne_zero (hn n) hne)⟩
    have h : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [t, Function.comp_apply, Complex.ofReal_zero, zero_mul] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp h).mul_const (d H)

private theorem tends_sum (n : ℕ) (f : Fin n → ℂ → ℂ)
    (hf : ∀ j, Tendsto (fun m => f j (t m)) atTop (𝓝 (f j 0))) :
    Tendsto (fun m => (∑ j, f j) (t m)) atTop (𝓝 ((∑ j, f j) 0)) := by
  simp only [Finset.sum_apply]
  exact tendsto_finsetSum _ (fun j _ => hf j)

/-- Pass a scalar-corrected identity from regular points to the assigned smooth
value. Compact-finite tests suffice even for the moving target functional. -/
theorem whittaker_of_limit {A : w.MeromorphicFamily σ (ν 0)}
    {Ω : ∀ z, Whittaker.functionals U χ (Ind P σ (ν z))}
    {Ω' : ∀ z, Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter (ν z)))}
    (hA : A.RegularAt (ν 0)) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
    (ho : LineForms σ ν Ω) (hw : LineForms (w.act σ) (fun z => w.parameter (ν z)) Ω')
    (hp : ContinuousAt ν 0) (ht : Tendsto t atTop (𝓝 0)) (hr : ∀ n, ν (t n) ∈ A.regular)
    {c : ℂ → ℂ} (hc : Tendsto (fun n => c (t n)) atTop (𝓝 1))
    (he : ∀ᶠ n in atTop, ∀ F ∈ kFiniteVectors (Ind P σ (ν 0)) R.maximalCompact,
      let f := flatTransport σ (ν 0) (ν (t n)) F
      c (t n) * (Ω' (t n)).val (A.op (ν (t n)) f) = (Ω (t n)).val f) :
    w.WhittakerEquation σ (ν 0) (A.op (ν 0)) (Ω 0) (Ω' 0) := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (ν 0)) := P.smoothInductionTopology σ (ν 0)
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth (w.act σ) (w.parameter (ν 0))) :=
    Q.smoothInductionTopology (w.act σ) (w.parameter (ν 0))
  apply DFunLike.coe_injective
  apply (smoothPresentation σ (ν 0) hσ).ext_of_kFinite (hw.continuous.comp hA.continuous) ho.continuous
  intro F hF
  have hv : Tendsto (fun n => ν (t n)) atTop (𝓝[A.regular] (ν 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp.tendsto.comp ht, Eventually.of_forall hr⟩
  have hl := hw.pairing (p := ν) (fun z => A.op (ν z)) ha hF
    (fun f => Tendsto (fun n => f (t n)) atTop (𝓝 (f 0))) tends_sum
    (fun _ _ hf hg => hf.mul hg) (fun f hf => (hf 0 (mem_univ _)).continuousAt.tendsto.comp ht)
    (fun L => (hA.test F hF L).tendsto.comp hv)
  have hj := (ho.analytic _ (flatTransport_flat ν F) 0 (mem_univ _)).continuousAt.tendsto.comp ht
  have eq := tendsto_nhds_unique_of_eventuallyEq (hc.mul hl) hj
    (he.mono fun _ h => h F hF)
  simp only [one_mul, flatTransport_self] at eq
  exact eq

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.MeromorphicFamily
