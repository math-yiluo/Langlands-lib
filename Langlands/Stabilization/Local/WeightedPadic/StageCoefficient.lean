import Langlands.Stabilization.Local.WeightedPadic.IntertwiningCoefficientProof
import Langlands.Stabilization.Local.WeightedPadic.StageRadicalQuotientProof
import Langlands.Stabilization.Local.WeightedPadic.StageCompressionProof

/-! # Comparing two denominator convolutions along a height projection -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.StageCoefficient
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral StandardChart TwistPolynomial
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

private theorem grouped (ρ : B →+ A) (s t : Finset B) (p d : B → ℂ) (f : A → ℂ) (g : B → ℂ)
    (hp : ∀ y ∉ s, p y = 0) (he : ∀ y, p y = ∑ z ∈ t, d z * g (y-z))
    (h : ∀ x, HasSum (fun y => if ρ y = x then g y else 0) (f x)) :
    HasSum (fun x => ∑ z ∈ t, d z * f (x-ρ z)) (∑ y ∈ s, p y) := by
  have hh : HasSum (fun x => ∑ y ∈ s, if ρ y = x then p y else 0) (∑ y ∈ s, p y) :=
    hasSum_sum fun y _ => hasSum_ite_eq' (ρ y) (p y)
  apply hh.congr_fun
  intro x
  have hv : HasSum (fun y => if ρ y = x then p y else 0)
      (∑ z ∈ t, d z * f (x-ρ z)) := by
    have hu : HasSum (fun y => ∑ z ∈ t, d z * (if ρ (y-z) = x-ρ z then g (y-z) else 0))
        (∑ z ∈ t, d z * f (x-ρ z)) := by
      apply hasSum_sum
      intro z _
      exact ((Equiv.subRight z).hasSum_iff.mpr (h (x-ρ z))).mul_left (d z)
    apply hu.congr_fun
    intro y
    by_cases hy : ρ y = x <;> simp [map_sub, hy, he]
  apply hv.unique
  apply hasSum_sum_of_ne_finset_zero
  intro y hy
  simp [hp y hy]

/-- The two numerators have the same value after clearing denominators.
Only the sums over individual projection fibers need converge. -/
theorem cross_sum (ρ : B →+ A) (s t : Finset A) (s' t' : Finset B)
    (p d : A → ℂ) (p' d' : B → ℂ) (f : A → ℂ) (g : B → ℂ)
    (hp : ∀ x ∉ s, p x = 0) (hp' : ∀ y ∉ s', p' y = 0)
    (he : ∀ x, p x = ∑ z ∈ t, d z * f (x-z))
    (he' : ∀ y, p' y = ∑ z ∈ t', d' z * g (y-z))
    (h : ∀ x, HasSum (fun y => if ρ y = x then g y else 0) (f x)) :
    (∑ z ∈ t', d' z) * (∑ x ∈ s, p x) = (∑ z ∈ t, d z) * (∑ y ∈ s', p' y) := by
  have hs : HasSum p (∑ x ∈ s, p x) := hasSum_sum_of_ne_finset_zero hp
  have ht := grouped ρ s' t' p' d' f g hp' he' h
  have h₁ : HasSum (fun x => ∑ y ∈ t', d' y * p (x-ρ y))
      ((∑ z ∈ t', d' z) * (∑ x ∈ s, p x)) := by
    rw [Finset.sum_mul]
    exact hasSum_sum fun y _ => ((Equiv.subRight (ρ y)).hasSum_iff.mpr hs).mul_left (d' y)
  have h₂ : HasSum (fun x => ∑ y ∈ t, d y * ∑ z ∈ t', d' z * f (x-y-ρ z))
      ((∑ z ∈ t, d z) * (∑ y ∈ s', p' y)) := by
    rw [Finset.sum_mul]
    exact hasSum_sum fun y _ => ((Equiv.subRight y).hasSum_iff.mpr ht).mul_left (d y)
  apply h₁.unique
  apply h₂.congr_fun
  intro x
  simp only [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [sub_right_comm, mul_left_comm]

private theorem fiber_hasSum [Countable B] {D : Type*} [MeasurableSpace D] (m : Measure D)
    (ρ : B →+ A) (q : D → B) (hq : ∀ y, MeasurableSet {a | q a = y})
    (f : D → ℂ) (x : A) (hf : IntegrableOn f {a | ρ (q a) = x} m) :
    HasSum (fun y => if ρ y = x then ∫ a in {a | q a = y}, f a ∂m else 0)
      (∫ a in {a | ρ (q a) = x}, f a ∂m) := by
  have hd : Pairwise (fun y z => Disjoint {a | q a = y} {a | q a = z}) := by
    intro y z hyz
    exact Set.disjoint_left.mpr (fun _ hy hz => hyz (hy.symm.trans hz))
  have hh := hasSum_integral_iUnion hq hd
    (Integrable.integrableOn hf (s := ⋃ y, {a | q a = y}))
  rw [show (⋃ y, {a | q a = y}) = Set.univ by ext; simp, setIntegral_univ] at hh
  apply hh.congr_fun
  intro y
  rw [Measure.restrict_restrict (hq y)]
  by_cases hy : ρ y = x
  · rw [ite_eq_left hy, Set.inter_eq_left.mpr]
    intro a ha
    exact (congrArg ρ (show q a = y from ha)).trans hy
  · rw [ite_eq_right hy, Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr ?_), setIntegral_empty]
    intro a ha hb
    exact hy ((congrArg ρ (show q a = y from ha)).symm.trans hb)

theorem transfer [Countable B] {D D' : Type*} [TopologicalSpace D] [TopologicalSpace D']
    [MeasurableSpace D] [MeasurableSpace D'] [BorelSpace D] [BorelSpace D']
    {m : Measure D} {n : Measure D'} [IsFiniteMeasureOnCompacts n]
    (ρ : B →+ A) (q : D → A) (q' : D' → B) (f : D → ℂ) (g : D' → ℂ)
    (j : D ≃ₜ D') {c : ℝ} (hc : 0 < c) (hm : m.map j = ENNReal.ofReal c • n)
    (hq : ∀ a, ρ (q' (j a)) = q a) (hg : ∀ a, g (j a) = f a)
    (hk : ∀ x, IsCompact {a | q a = x}) (hl : IsLocallyConstant q')
    (hcg : IsLocallyConstant g) (x : A) :
    HasSum (fun y => if ρ y = x then ∫ a in {a | q' a = y}, (c : ℂ) * g a ∂n else 0)
      (∫ a in {a | q a = x}, f a ∂m) := by
  let S := {b | ρ (q' b) = x}
  have he : j ⁻¹' S = {a | q a = x} := by ext a; simp [S, hq]
  have hs : IsCompact S := by
    rw [← Set.image_preimage_eq S j.surjective, he]
    exact (hk x).image j.continuous
  have hi : IntegrableOn (fun a => (c : ℂ) * g a) S n :=
    by
      have hcont : Continuous (fun a => (c : ℂ) * g a) := continuous_const.mul hcg.continuous
      obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hcont.continuousOn
      have : IsFiniteMeasure (n.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩
      apply Integrable.mono' (integrable_const C) hcont.aestronglyMeasurable
      filter_upwards [ae_restrict_mem ((hl.comp ρ).isOpen_fiber x).measurableSet] with a ha
      exact hC a ha
  have hv := fiber_hasSum n ρ q' (fun y => (hl.isOpen_fiber y).measurableSet) _ x hi
  have hmap := setIntegral_map_equiv («μ» := m) j.toMeasurableEquiv g S
  change (∫ b in S, g b ∂m.map j) = ∫ a in j ⁻¹' S, g (j a) ∂m at hmap
  simp only [he, hg, hm, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal hc.le, Complex.real_smul] at hmap
  rw [← hmap, ← integral_const_mul]
  exact hv

end

universe u v r t

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {L Q : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ} {τ : TemperedOmega.{u} M}
  {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  {H' : Type t} [NormedAddCommGroup H'] [NormedSpace ℂ H'] [FiniteDimensional ℂ H']
  {m : RadicalMeasure L Q} {i : H →ₗ[ℂ] sections L e τ 0} {j : H' →ₗ[ℂ] sections Q e τ 0}
  {A : IntertwinerFraction Λ H H'} {N : OpenSubgroup (rationalPoints X.G)}

/-- Evaluate the tested numerator at any unitary twist off the denominator zero set. -/
theorem evaluated_of_den_ne (hL : CommonLevi L Q) (hΛ : FullLattice Λ)
    (hN : N.toSubgroup ≤ L.L.chart.K)
    (hi : FixedBlock L e τ N i) (hj : FixedBlock Q e τ N j) (hA : A.Continues L Q e τ m i j)
    (s : RealTorus Λ) (hs : laurent A.den (fun x => phase x s) ≠ 0) (v : H) (k : Q.L.chart.K)
    (l : Module.Dual ℂ τ.π) :
    ∃ p : Λ → ℂ, (∀ x ∉ A.num.support, p x = 0) ∧
      (∀ x, p x = ∑ y ∈ A.den.support, (phase y s * A.den y) *
        ∫ a in {a | qHeight L e Q k.val a = x - y}, phase (qHeight L e Q k.val a) s *
          l (qSection L e τ Q (i v) k.val a) ∂m.ν) ∧
      (∑ x ∈ A.num.support, p x) = laurent A.den (fun x => phase x s) *
        l ((j (A.imaginary s v)).val k.val) := by
  let R : (H →L[ℂ] H') →ₗ[ℂ] ℂ :=
    { toFun := fun T => l ((j (T v)).val k.val)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  refine ⟨fun x => phase x s * R (A.num x), ?_, ?_, ?_⟩
  · intro x hx
    simp [Finsupp.notMem_support_iff.mp hx]
  · intro x
    change phase x s * l ((j (A.num x v)).val k.val) = _
    rw [intertwiningCoefficient hL hΛ hN hi hj hA v k l x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    have hp := val_add (unitary s) y (x-y)
    simp only [val_unitary, add_sub_cancel] at hp
    rw [hp, mul_assoc, mul_left_comm (phase (x-y) s), ← mul_assoc, ← integral_const_mul]
    congr 1
    apply setIntegral_congr_fun ((qHeight_lc L Q e k.val).isOpen_fiber _).measurableSet
    intro a ha
    dsimp only
    rw [show qHeight L e Q k.val a = x-y from ha]
  · have hh := congrArg R (value_eq (A := A) hs)
    rw [map_smul, smul_eq_mul] at hh
    unfold laurent Finsupp.sum at hh
    simp only [map_sum, map_smul, smul_eq_mul] at hh
    exact hh

theorem evaluated (hL : CommonLevi L Q) (hΛ : FullLattice Λ) (hN : N.toSubgroup ≤ L.L.chart.K)
    (hi : FixedBlock L e τ N i) (hj : FixedBlock Q e τ N j) (hA : A.Continues L Q e τ m i j)
    (s : RealTorus Λ) (hs : s ∈ A.regular) (v : H) (k : Q.L.chart.K)
    (l : Module.Dual ℂ τ.π) :
    ∃ p : Λ → ℂ, (∀ x ∉ A.num.support, p x = 0) ∧
      (∀ x, p x = ∑ y ∈ A.den.support, (phase y s * A.den y) *
        ∫ a in {a | qHeight L e Q k.val a = x - y}, phase (qHeight L e Q k.val a) s *
          l (qSection L e τ Q (i v) k.val a) ∂m.ν) ∧
      (∑ x ∈ A.num.support, p x) = laurent A.den (fun x => phase x s) *
        l ((j (A.imaginary s v)).val k.val) := by
  exact evaluated_of_den_ne hL hΛ hN hi hj hA s hs.1 v k l

end

end Langlands.Stabilization.Local.WeightedPadic.StageCoefficient
