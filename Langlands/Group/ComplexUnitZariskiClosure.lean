import Langlands.AlgebraicGeometry.PointTopology.ConnectedComplexAffinePoints
import Langlands.AlgebraicGeometry.PointTopology.Localization
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Nullstellensatz

/-! # Zariski closure in the units of a finite-dimensional complex algebra -/

noncomputable section

set_option autoImplicit false

namespace Langlands.ComplexUnitZariskiClosure

open Filter Ideal MvPolynomial Set Topology

section Algebraic

variable {B ι : Type*} [Ring B] [Algebra ℂ B] [Fintype ι]
  (b : Module.Basis ι ℂ B)

/-- The linear polynomial for a functional in the coordinates of a finite basis. -/
def linearPolynomial (f : B →ₗ[ℂ] ℂ) : MvPolynomial ι ℂ :=
  ∑ i, C (f (b i)) * X i

@[simp] theorem eval_linearPolynomial (f : B →ₗ[ℂ] ℂ) (x : B) :
    aeval (b.equivFun x) (linearPolynomial b f) = f x := by
  calc
    _ = ∑ i, f (b i) * b.repr x i := by simp [linearPolynomial, Module.Basis.equivFun_apply]
    _ = f (∑ i, b.repr x i • b i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = f x := congrArg f (b.sum_repr x)

private def compLinear (f : B →ₗ[ℂ] B) (p : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  bind₁ (fun i => linearPolynomial b ((b.coord i).comp f)) p

@[simp] private theorem eval_compLinear (f : B →ₗ[ℂ] B) (p : MvPolynomial ι ℂ) (x : B) :
    aeval (b.equivFun x) (compLinear b f p) = aeval (b.equivFun (f x)) p := by
  rw [compLinear, aeval_bind₁]
  have h : (fun i => aeval (b.equivFun x) (linearPolynomial b ((b.coord i).comp f))) =
      b.equivFun (f x) := by
    funext i
    rw [eval_linearPolynomial]
    rfl
  rw [h]

/-- The polynomials in the coordinates of an algebra element that vanish on a set of units. -/
def vanishing (S : Set Bˣ) : Ideal (MvPolynomial ι ℂ) :=
  vanishingIdeal ℂ ((fun u : Bˣ => b.equivFun (u : B)) '' S)

theorem mem_vanishing {S : Set Bˣ} {p : MvPolynomial ι ℂ} :
    p ∈ vanishing b S ↔ ∀ u ∈ S, aeval (b.equivFun (u : B)) p = 0 := by
  rw [vanishing, mem_vanishingIdeal_iff]
  exact forall_mem_image

/-- The common zero set on units of the polynomials vanishing on `S`. -/
def locus (S : Set Bˣ) : Set Bˣ :=
  {u | ∀ p ∈ vanishing b S, aeval (b.equivFun (u : B)) p = 0}

theorem subset_locus (S : Set Bˣ) : S ⊆ locus b S :=
  fun _ hu _ hp => (mem_vanishing b).mp hp _ hu

private theorem locus_left_mul_image (a : Bˣ) (S : Set Bˣ) :
    locus b ((a * ·) '' locus b S) ⊆ (a * ·) '' locus b S := by
  intro u hu
  refine ⟨a⁻¹ * u, ?_, by simp⟩
  intro p hp
  let f : B →ₗ[ℂ] B := Algebra.lmul ℂ B (↑a⁻¹ : B)
  have hq : compLinear b f p ∈ vanishing b ((a * ·) '' locus b S) := by
    apply (mem_vanishing b).mpr
    rintro _ ⟨v, hv, rfl⟩
    rw [eval_compLinear]
    simpa [f, ← Units.val_mul] using hv p hp
  have hv := hu (compLinear b f p) hq
  rwa [eval_compLinear] at hv

private theorem locus_mul_mem (S : Subgroup Bˣ) {u v : Bˣ}
    (hu : u ∈ locus b S) (hv : v ∈ locus b S) : u * v ∈ locus b S := by
  intro p hp
  let f : B →ₗ[ℂ] B := (LinearMap.mul ℂ B).flip (v : B)
  have hq : compLinear b f p ∈ vanishing b S := by
    apply (mem_vanishing b).mpr
    intro s hs
    let g : B →ₗ[ℂ] B := Algebra.lmul ℂ B (s : B)
    have hr : compLinear b g p ∈ vanishing b S := by
      apply (mem_vanishing b).mpr
      intro t ht
      rw [eval_compLinear]
      exact (mem_vanishing b).mp hp (s * t) (S.mul_mem hs ht)
    rw [eval_compLinear]
    exact (eval_compLinear b g p (v : B)) ▸ hv (compLinear b g p) hr
  exact (eval_compLinear b f p (u : B)) ▸ hu (compLinear b f p) hq

private theorem locus_inv_mem (S : Subgroup Bˣ) {u : Bˣ}
    (hu : u ∈ locus b S) : u⁻¹ ∈ locus b S := by
  classical
  let T (n : ℕ) := ((u ^ n) * ·) '' locus b S
  have hT : Antitone T := by
    apply antitone_nat_of_succ_le
    rintro n _ ⟨x, hx, rfl⟩
    exact ⟨u * x, locus_mul_mem b S hu hx, by simp only [pow_succ, mul_assoc]⟩
  let J : ℕ →o Ideal (MvPolynomial ι ℂ) :=
    ⟨fun n => vanishing b (T n), fun _ _ hnm =>
      vanishingIdeal_anti_mono (Set.image_mono (hT hnm))⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherianRing (MvPolynomial ι ℂ)) J
  have hmem : u ^ n ∈ T n := ⟨1, subset_locus b S S.one_mem, mul_one _⟩
  have hnext : u ^ n ∈ locus b (T (n + 1)) := by
    intro p hp
    have hj : vanishing b (T n) = vanishing b (T (n + 1)) := hn (n + 1) (Nat.le_succ n)
    exact (mem_vanishing b).mp (hj.symm ▸ hp) _ hmem
  obtain ⟨x, hx, heq⟩ := locus_left_mul_image b (u ^ (n + 1)) S hnext
  change u ^ (n + 1) * x = u ^ n at heq
  have hxu : x = u⁻¹ := by
    apply mul_left_cancel (a := u ^ (n + 1))
    rw [heq, pow_succ, mul_assoc, mul_inv_cancel, mul_one]
  exact hxu ▸ hx

/-- The Zariski closure of a subgroup inside the units is a subgroup. -/
def subgroup (S : Subgroup Bˣ) : Subgroup Bˣ where
  carrier := locus b S
  one_mem' := subset_locus b S S.one_mem
  mul_mem' := locus_mul_mem b S
  inv_mem' := locus_inv_mem b S

end Algebraic

section Analytic

variable {B ι : Type*} [NormedRing B] [NormedAlgebra ℂ B] [FiniteDimensional ℂ B]
  [Fintype ι] (b : Module.Basis ι ℂ B)

/-- Polynomial evaluation along an entire curve is entire. -/
theorem analytic_eval {f : ℂ → B} (hf : AnalyticOnNhd ℂ f univ) (p : MvPolynomial ι ℂ) :
    AnalyticOnNhd ℂ (fun z => aeval (b.equivFun (f z)) p) univ := by
  intro z hz
  have hp : AnalyticAt ℂ (fun x : B => eval (b.equivFun x) p) (f z) :=
    AnalyticOnNhd.eval_linearMap b.equivFun.toLinearMap p _ (mem_univ _)
  exact hp.comp (hf z hz)

/-- The identity principle on a real interval in the complex line. -/
theorem entire_eq_zero_of_eventually_real {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f (t : ℂ) = 0) : ∀ z, f z = 0 := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero] using ht
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 :=
    ht.frequently (h.filter_mono nhdsWithin_le_nhds).frequently
  exact fun z => hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ _) hfreq (mem_univ z)

/-- When any two elements can be joined by an entire curve whose real slice stays in the set,
its complex polynomial vanishing ideal is prime. -/
theorem vanishing_isPrime {S : Set Bˣ} (hne : S.Nonempty)
    (hcurve : ∀ u ∈ S, ∀ v ∈ S, ∃ f : ℂ → B,
      f 0 = (u : B) ∧ f 1 = (v : B) ∧ AnalyticOnNhd ℂ f univ ∧
        ∀ t : ℝ, f (t : ℂ) ∈ (Units.val : Bˣ → B) '' S) :
    (vanishing b S).IsPrime := by
  apply Ideal.isPrime_iff.mpr
  refine ⟨?_, ?_⟩
  · intro htop
    obtain ⟨u, hu⟩ := hne
    have h : (1 : MvPolynomial ι ℂ) ∈ vanishing b S := htop ▸ Submodule.mem_top
    simpa using (mem_vanishing b).mp h u hu
  · intro p q hpq
    by_cases hp : p ∈ vanishing b S
    · exact Or.inl hp
    right
    apply (mem_vanishing b).mpr
    intro v hv
    rw [mem_vanishing] at hp
    push Not at hp
    obtain ⟨u, hu, hpu⟩ := hp
    obtain ⟨f, h0, h1, hf, hreal⟩ := hcurve u hu v hv
    have hpₐ := analytic_eval b hf p
    have hqₐ := analytic_eval b hf q
    have hnonzero : ∀ᶠ t : ℝ in 𝓝 0, aeval (b.equivFun (f (t : ℂ))) p ≠ 0 := by
      have hc : ContinuousAt (fun t : ℝ => aeval (b.equivFun (f (t : ℂ))) p) 0 :=
        (hpₐ ((0 : ℝ) : ℂ) (mem_univ _)).continuousAt.comp Complex.continuous_ofReal.continuousAt
      apply hc.eventually_ne
      simpa only [Function.comp_apply, Complex.ofReal_zero, h0] using hpu
    have hzero := entire_eq_zero_of_eventually_real hqₐ (by
      filter_upwards [hnonzero] with t ht
      obtain ⟨w, hw, hwt⟩ := hreal t
      have hw0 := (mem_vanishing b).mp hpq w hw
      rw [map_mul, hwt] at hw0
      exact (mul_eq_zero.mp hw0).resolve_left ht)
    simpa only [h1] using hzero 1

/-- The complex subgroup cut out by the vanishing ideal is topologically closed. -/
theorem isClosed_subgroup (S : Subgroup Bˣ) : IsClosed (subgroup b S : Set Bˣ) := by
  change IsClosed (locus b S)
  have h : locus b S = ⋂ p : vanishing b S,
      {u : Bˣ | aeval (b.equivFun (u : B)) (p : MvPolynomial ι ℂ) = 0} := by
    ext u
    simp only [locus, mem_ofPred_eq, mem_iInter, Subtype.forall]
  rw [h]
  refine isClosed_iInter fun p => isClosed_eq ?_ continuous_const
  exact (continuousOn_univ.mp
    (AnalyticOnNhd.eval_linearMap b.equivFun.toLinearMap p.val).continuousOn).comp Units.continuous_val

open Langlands.AlgebraicGeometry.PointTopology in
/-- A prime vanishing ideal gives a connected complex subgroup in the norm topology. -/
theorem connectedSpace_subgroup (S : Subgroup Bˣ) (hprime : (vanishing b S).IsPrime) :
    ConnectedSpace (subgroup b S) := by
  classical
  let M : Matrix ι ι (MvPolynomial ι ℂ) :=
    fun i j => linearPolynomial b ((b.coord i).comp ((LinearMap.mul ℂ B).flip (b j)))
  let d := M.det
  have hdet (x : B) : aeval (b.equivFun x) d = (Algebra.leftMulMatrix b x).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    change aeval (b.equivFun x)
      (linearPolynomial b ((b.coord i).comp ((LinearMap.mul ℂ B).flip (b j)))) = _
    rw [eval_linearPolynomial]
    simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  have hunit (x : B) : aeval (b.equivFun x) d ≠ 0 ↔ IsUnit x := by
    rw [hdet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, Algebra.leftMulMatrix_apply,
      LinearMap.isUnit_toMatrix_iff, Algebra.lmul_isUnit_iff]
  let J := vanishing b S
  let : J.IsPrime := hprime
  let D := MvPolynomial ι ℂ ⧸ J
  let q : MvPolynomial ι ℂ →ₐ[ℂ] D := Ideal.Quotient.mkₐ ℂ J
  let d' := q d
  have hd' : d' ≠ 0 := by
    intro hd
    have hdJ : d ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hd
    exact (hunit (1 : B)).mpr isUnit_one ((mem_vanishing b).mp hdJ 1 S.one_mem)
  let L := Localization.Away d'
  let : IsDomain L := Localization.Away.isDomain hd'
  let : ConnectedSpace (AlgPoint ℂ L ℂ) := AlgPoint.connectedSpace_of_complexDomain L
  let a := (Algebra.algHom ℂ D L).comp q
  let x (p : AlgPoint ℂ L ℂ) := b.equivFun.symm fun i => p (a (X i))
  have heval (p : AlgPoint ℂ L ℂ) : aeval (b.equivFun (x p)) = p.toAlgHom.comp a := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    exact congrFun (b.equivFun.apply_symm_apply (fun i => p (a (X i)))) i
  have hx (p : AlgPoint ℂ L ℂ) : IsUnit (x p) := by
    apply (hunit _).mp
    rw [heval]
    exact isUnit_iff_ne_zero.mp ((IsLocalization.map_units L
      (⟨d', Submonoid.mem_powers _⟩ : Submonoid.powers d')).map p.toAlgHom.toRingHom)
  let f (p : AlgPoint ℂ L ℂ) : subgroup b S := ⟨(hx p).unit, by
    intro r hr
    rw [IsUnit.unit_spec, heval]
    have hqr : q r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
    simpa [a, hqr] using p.toAlgHom.map_zero⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply Units.isOpenEmbedding_val.isEmbedding.isInducing.continuous_iff.mpr
    change Continuous (fun p => ((hx p).unit : B))
    simp only [IsUnit.unit_spec]
    exact b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_pi fun i => AlgPoint.continuous_eval (a (X i)))
  refine (show Function.Surjective f from ?_).connectedSpace hf
  intro u
  let p : AlgPoint ℂ D ℂ := AlgPoint.ofAlgHom
    (Ideal.Quotient.liftₐ J (aeval (b.equivFun (u.val : B))) u.property)
  have hp (r : MvPolynomial ι ℂ) : p (q r) = aeval (b.equivFun (u.val : B)) r := rfl
  have hpd' : IsUnit (p d') := by
    rw [hp, isUnit_iff_ne_zero]
    exact (hunit _).mpr u.val.isUnit
  let p' : AlgPoint ℂ L ℂ := (AlgPoint.localizationPointEquiv (S := ℂ) (L := L)
    (Submonoid.powers d')).symm ⟨p, (AlgPoint.unit_powers_iff d' p).mpr hpd'⟩
  refine ⟨p', Subtype.ext (Units.ext ?_)⟩
  change ((hx p').unit : B) = (u.val : B)
  rw [IsUnit.unit_spec]
  apply b.equivFun.injective
  change b.equivFun (b.equivFun.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  funext i
  change p' (algebraMap D L (q (X i))) = b.equivFun (u.val : B) i
  calc
    _ = p (q (X i)) :=
      AlgPoint.localizationPointEquiv_symm_algebraMap (Submonoid.powers d') _ _
    _ = _ := (hp (X i)).trans (aeval_X _ _)

end Analytic

end Langlands.ComplexUnitZariskiClosure
