import Langlands.Covering.KazhdanPatterson.KPTraceTwoSidedProduct
import Langlands.Covering.KazhdanPatterson.AdelicTopology
import Langlands.Analysis.ConvolutionIntegral

/-! # Convolution on a quotient of a restricted product -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Langlands.KazhdanPatterson
open Filter Function MeasureTheory Hecke
open scoped RestrictedProduct Classical

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H]
  [∀ i, TopologicalSpace (G i)] [TopologicalSpace H]

/-- A compactly supported restricted product lifted through a homomorphism. -/
structure kpTraceRestrictedFactors (q : (Πʳ i, [G i, K i]) →* H)
    (f : ∀ i, G i → ℂ) (F : H → ℂ) : Prop where
  cont : Continuous F
  compact : HasCompactSupport F
  localCont : ∀ i, Continuous (f i)
  localCompact : ∀ i, HasCompactSupport (f i)
  level : ∀ᶠ i in cofinite, ∀ k ∈ K i, f i k = 1
  product : ∀ x, F (q x) = ∏ᶠ i, f i (x i)

namespace kpTraceRestrictedFactors
private def insert (K : ∀ i, Subgroup (G i)) (S : Finset ι) (t : ∀ i : S, G i) : Πʳ i, [G i, K i] :=
  ⟨fun i => if hi : i ∈ S then (t ⟨i,hi⟩) else 1, by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with i hi
    rw [dite_eq_right (show i ∉ S from hi)]
    exact (K i).one_mem⟩

private theorem continuous_insert (K : ∀ i, Subgroup (G i)) (S : Finset ι) :
    Continuous (insert K S) := by
  let T := (S : Set ι)ᶜ
  have hT : cofinite ≤ 𝓟 T := le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite
  let f (t : ∀ i : S, G i) : Πʳ i, [G i, K i]_[𝓟 T] :=
    ⟨(insert K S t).1, eventually_principal.mpr fun i hi => by
      change (if h : i ∈ S then (t ⟨i,h⟩) else 1) ∈ K i
      rw [dite_eq_right (show i ∉ S from hi)]
      exact (K i).one_mem⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr <|
    continuous_pi fun i => by
      change Continuous (fun t : ∀ i : S, G i => if h : i ∈ S then (t ⟨i,h⟩) else (1 : G i))
      by_cases hi : i ∈ S
      · simp only [dite_eq_left hi]
        exact continuous_apply _
      · simp only [dite_eq_right hi]
        exact continuous_const
  exact (RestrictedProduct.continuous_inclusion hT).comp hf

variable {q : (Πʳ i, [G i, K i]) →* H} {F B : H → ℂ} {f b : ∀ i, G i → ℂ}

private theorem finite (h : kpTraceRestrictedFactors q f F) (x : Πʳ i, [G i, K i]) :
    HasFiniteMulSupport (fun i => f i (x i)) := by
  apply eventually_cofinite.mp
  filter_upwards [x.eventually,h.level] with i hi h1
  exact h1 _ hi

private theorem square (h : kpTraceRestrictedFactors q f F) :
    kpTraceRestrictedFactors q (fun i x => (Complex.normSq (f i x) : ℂ))
      (fun z => (Complex.normSq (F z) : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp h.cont),
    h.compact.comp_left (g := fun z => (Complex.normSq z : ℂ)) (by simp),
    fun i => Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp (h.localCont i)),
    fun i => (h.localCompact i).comp_left (g := fun z => (Complex.normSq z : ℂ)) (by simp),?_,?_⟩
  · filter_upwards [h.level] with i hi k hk
    simp [hi k hk]
  · intro x
    rw [h.product]
    exact MonoidHom.map_finprod (Complex.ofRealHom.toMonoidHom.comp Complex.normSq.toMonoidHom)
      (h.finite x)

variable [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  (μ : Measure H) [μ.IsHaarMeasure] [SigmaFinite μ] [μ.IsMulRightInvariant]
  (m : ∀ i, Measure (G i)) [∀ i, (m i).IsHaarMeasure] [∀ i, SigmaFinite (m i)]
  [∀ i, (m i).IsInvInvariant]

omit [MeasurableSpace H] [BorelSpace H] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)] in
private theorem kernel (hf : kpTraceRestrictedFactors q f F) (hb : kpTraceRestrictedFactors q b B)
    (x : Πʳ i, [G i, K i]) :
    kpTraceRestrictedFactors q (fun i y => f i y * b i (y⁻¹ * x i))
      (fun z => F z * B (z⁻¹ * q x)) := by
  refine ⟨hf.cont.mul (hb.cont.comp (continuous_inv.mul continuous_const)),
    hf.compact.mul_right (f' := fun z => B (z⁻¹ * q x)),
    fun i => (hf.localCont i).mul ((hb.localCont i).comp (continuous_inv.mul continuous_const)),
    fun i => (hf.localCompact i).mul_right (f' := fun y => b i (y⁻¹ * x i)),?_,?_⟩
  · filter_upwards [x.eventually,hf.level,hb.level] with i hi hi' hi'' k hk
    rw [hi' k hk,hi'' _ ((K i).mul_mem ((K i).inv_mem hk) hi),one_mul]
  · intro z
    rw [← map_inv,← map_mul,hf.product,hb.product,← finprod_mul_distrib (hf.finite z) (hb.finite (z⁻¹ * x))]
    rfl

theorem integral (hq : Continuous q) (hs : Surjective q)
    (hf : kpTraceRestrictedFactors q f F) (hb : kpTraceRestrictedFactors q b B)
    (S : Finset ι) (ht : ∀ i ∉ S, f i = b i) :
    (∏ i : S, ∫ x, b i x ∂m i) * (∫ z, F z ∂μ) =
      (∏ i : S, ∫ x, f i x ∂m i) * ∫ z, B z ∂μ := by
  apply kpTraceTwoSidedFactors.integral_finprod μ m S (hq.comp (continuous_insert K S))
    hf.cont hf.compact hb.cont hb.compact hf.localCont hf.localCompact hb.localCont hb.localCompact ht
  intro z
  obtain ⟨y,rfl⟩ := hs z
  refine ⟨y.val,hb.finite y,fun t => ?_⟩
  simp only [Function.comp_apply, ← map_inv, ← map_mul, hf.product, hb.product]
  have he (i : ι) : ((insert K S t)⁻¹ : Πʳ i, [G i, K i]) i =
      (if hi : i ∈ S then t ⟨i,hi⟩ else 1)⁻¹ := rfl
  constructor <;> apply finprod_congr <;> intro i <;> by_cases hi : i ∈ S <;>
    simp [RestrictedProduct.mul_apply, he, hi, div_eq_mul_inv] <;> rfl

private theorem square_ne_zero {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [Group X] (ν : Measure X) [ν.IsHaarMeasure] {g : X → ℂ}
    (hc : Continuous g) (hk : HasCompactSupport g) {x : X} (hx : g x ≠ 0) :
    (∫ y, (Complex.normSq (g y) : ℂ) ∂ν) ≠ 0 := by
  rw [integral_complex_ofReal, Ne, Complex.ofReal_eq_zero]
  exact ((Complex.continuous_normSq.comp hc).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hk.comp_left (g := Complex.normSq) (by simp)) (fun y => Complex.normSq_nonneg (g y))
    (x := x) (Complex.normSq_pos.mpr hx).ne').ne'

/-- The two factors pair to the squared norm over the levels off a finite set. -/
def SquareTail (K : ∀ i, Subgroup (G i)) (f b : ∀ i, G i → ℂ) : Prop :=
  ∀ᶠ i in cofinite, ∀ k ∈ K i, ∀ y, f i y * b i (y⁻¹ * k) = (Complex.normSq (f i y) : ℂ)

/-- If each local convolution gives the desired local function up to nonzero
scale, so does the global convolution. At all but finitely many indices the kernel over
level elements must coincide with the squared absolute value of the first factor. -/
theorem convolution (hq : Continuous q) (hs : Surjective q)
    (hf : kpTraceRestrictedFactors q f F) (hb : kpTraceRestrictedFactors q b B)
    {u : ∀ i, G i → ℂ} {U : H → ℂ} (hu : kpTraceRestrictedFactors q u U)
    (ht : SquareTail K f b)
    (hc : ∀ i, ∃ c : ℂ, c ≠ 0 ∧ ∀ x, convolutionIntegral (m i) (f i) (b i) x = c * u i x) :
    ∃ a : ℂ, U = a • convolutionIntegral μ F B := by
  unfold SquareTail at ht
  by_cases hz : U = 0
  · exact ⟨0, by rw [hz, zero_smul]⟩
  choose c hcn hconv using hc
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hz
  obtain ⟨x,rfl⟩ := hs z
  change U (q x) ≠ 0 at hz
  rw [hu.product] at hz
  have hne (i) : ∃ y, f i y ≠ 0 := by
    have hi : u i (x i) ≠ 0 := fun h => hz (finprod_eq_zero _ i h (hu.finite x))
    have ht' : convolutionIntegral (m i) (f i) (b i) (x i) ≠ 0 := by
      rw [hconv]
      exact mul_ne_zero (hcn i) hi
    obtain ⟨y,hy⟩ := exists_ne_zero_of_integral_ne_zero ht'
    exact ⟨y,left_ne_zero_of_mul hy⟩
  choose y hy using hne
  let w : Πʳ i, [G i, K i] := ⟨fun i => if f i 1 = 0 then y i else 1, by
    filter_upwards [hf.level] with i hi
    simp [hi 1 (K i).one_mem]⟩
  have hF : F (q w) ≠ 0 := by
    rw [hf.product]
    apply finprod_ne_zero
    intro i
    change f i (if f i 1 = 0 then y i else 1) ≠ 0
    split
    · exact hy i
    · assumption
  let d := fun i => ∫ y, (Complex.normSq (f i y) : ℂ) ∂m i
  let D := ∫ y, (Complex.normSq (F y) : ℂ) ∂μ
  have hD : D ≠ 0 := square_ne_zero μ hf.cont hf.compact hF
  have he : ∀ᶠ i in cofinite, d i = c i := by
    filter_upwards [ht,hu.level] with i hi hi'
    unfold d
    simp_rw [← hi 1 (K i).one_mem]
    exact (hconv i 1).trans (by rw [hi' 1 (K i).one_mem, mul_one])
  refine ⟨(∏ᶠ i, d i / c i) / D, ?_⟩
  funext z
  obtain ⟨a,rfl⟩ := hs z
  let S := (eventually_cofinite.mp (ht.and (he.and (hu.level.and a.eventually)))).toFinset
  have hout (i) (hi : i ∉ S) :
      (∀ k ∈ K i, ∀ y, f i y * b i (y⁻¹ * k) = (Complex.normSq (f i y) : ℂ)) ∧
      d i = c i ∧ (∀ k ∈ K i, u i k = 1) ∧ a i ∈ K i := by
    by_contra hn
    exact hi (Set.Finite.mem_toFinset _ |>.mpr hn)
  have h := (hf.kernel hb a).integral μ m hq hs hf.square S
    (fun i hi => funext ((hout i hi).1 (a i) (hout i hi).2.2.2))
  change (∏ i : S, d i) * convolutionIntegral μ F B (q a) =
    (∏ i : S, convolutionIntegral (m i) (f i) (b i) (a i)) * D at h
  simp_rw [hconv,Finset.prod_mul_distrib] at h
  have h1 : mulSupport (fun i => d i / c i) ⊆ S := by
    intro i hi
    by_contra hn
    exact hi (by dsimp only; rw [(hout i hn).2.1,div_self (hcn i)])
  have h2 : mulSupport (fun i => u i (a i)) ⊆ S := by
    intro i hi
    by_contra hn
    exact hi ((hout i hn).2.2.1 _ (hout i hn).2.2.2)
  rw [hu.product, Pi.smul_apply, smul_eq_mul,finprod_eq_prod_of_mulSupport_subset _ h1,
    finprod_eq_prod_of_mulSupport_subset _ h2,
    Finset.prod_div_distrib,div_div,div_mul_eq_mul_div,eq_div_iff]
  · rw [Finset.prod_coe_sort S d, Finset.prod_coe_sort S c,
      Finset.prod_coe_sort S (fun i => u i (a i))] at h
    rw [h]
    ring
  · exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hcn i) hD

end kpTraceRestrictedFactors
end Langlands.KazhdanPatterson
