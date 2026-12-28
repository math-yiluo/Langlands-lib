import Langlands.Endoscopy.EllipticSL2.RealProductFiniteOrbits

/-! # Comparing auxiliary and genuine orbital products after grouping repeated lifts -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open Langlands.HarmonicAnalysis MeasureTheory Langlands.Global Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
attribute [local instance high] torusTopology
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  (r : I ↪ RealPlace K) {S : Finset (FinitePlace K)} {d : K} {W : Set (Coordinates S)}
  (hW : IsOpen W)

variable [Fintype I] [Nonempty I] [DecidableEq I] [Fintype J] [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (hinj : Function.Injective z)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i))) (t : I → ℝˣ)
  (p : J → (I → Bool) → LocalRow d W →₀ ℂ)

variable [Fintype H] [DecidableEq J] (π : H → J) (c : H → LocalRow d W →₀ ℂ) (a : I → ℝˣ)
  {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i x h, CompatibleOrbits (μ i) (dt i) (ν i x h))
  (σ : globalSamples r S d W → Pairs (radicands r d)) (b : H → Pairs (radicands r d))
  (hσ : ∀ v, project (genuine _) (roots (σ v)) = v.val)
  (hb : ∀ j, project (genuine _) (roots (b j)) = z (π j))

variable {ρ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ}
  (hρ : ∀ i, (fun y => (ρ i y : ℂ)) ∈ smoothUnits (radicands r d i))
  (χ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ)
  (θ : ∀ i, Torus (radicands r d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (radicands r d i) (χ i))
  (hθ : ∀ i x, rootParameter (χ i) x * θ i (hilbertMap (radicands r d i) x) = 1)

def finiteGenuineValues := values fun f =>
  liftedValues (genuine (radicands r d)) (orbitalSum hz A fun j e => finiteDistribution (p j e) f)
    (roots ∘ b) (fun k => finiteDistribution (c k) f)

include hW hinj hu hν hσ hb in
theorem existsUnique_finiteGenuine :
    ∃! p : J → (I → Bool) → LocalRow d W →₀ ℂ,
      Interpolates (genuineRows r (sample (finiteTest d W)) a t ν σ)
        (finiteGenuineValues r hz A p c b) := by
  let m := fun k => (weight (genuine _) (roots (b k)) : ℂ)
  let C := factors μ dt (realLambda ∘ a) t
  let P := fun (j : J) (e : I → Bool) =>
    (∏ i, ((sign (e i) : ℂ) * C i / (A j i (e i)).scale)) • gather π m c j
  have hp (w : LocalRow d W) :
      (fun j e => P j e w) = weights hz A C (collect π fun k => c k w * m k) := by
    funext j e
    unfold P weights
    rw [Finsupp.smul_apply, smul_eq_mul, gather_apply, mul_comm]
  refine ⟨P, (finite_genuine_iff r hW hz A hinj μ dt t P π c a ν hu hν σ b hσ hb).mpr hp, ?_⟩
  intro P' hP'
  have he := (finite_genuine_iff r hW hz A hinj μ dt t P' π c a ν hu hν σ b hσ hb).mp hP'
  funext j e
  exact Finsupp.ext fun w => congrFun (congrFun ((he w).trans (hp w).symm) j) e

def finiteAuxiliaryValues := values fun f =>
  liftedValues (classicalTests hρ) (orbitalSum hz A fun j e => finiteDistribution (p j e) f)
    (units ∘ b) (fun k => finiteDistribution (c k) f)

/-- A common unit depending on the global sample is allowed in the auxiliary rows. -/
def scaledSample (Q : Row d W → ℂˣ) (f : SchwartzBruhat (Coordinates S)) (v : Row d W) : ℂ :=
  sample (finiteTest d W) f v * (Q v : ℂ)

variable (Q : Row d W → ℂˣ)

include hW hinj hu hν hσ hb hχ hθ in
theorem finite_auxiliary_iff :
    Interpolates (auxiliaryRows r (scaledSample Q) a t ν σ hρ χ θ s)
      (finiteAuxiliaryValues r hz A p c b hρ) ↔
      ∀ w, (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
        (collect π fun k => c k w * (character ρ (b k) : ℂ) *
          (weight (genuine _) (roots (b k)) : ℂ)) := by
  let c' := fun k => (character ρ (b k) : ℂ) • c k
  have he : Interpolates (auxiliaryRows r (scaledSample Q) a t ν σ hρ χ θ s)
      (finiteAuxiliaryValues r hz A p c b hρ) ↔
      Interpolates (genuineRows r (sample (finiteTest d W)) a t ν σ)
        (finiteGenuineValues r hz A p c' b) := by
    unfold auxiliaryRows finiteAuxiliaryValues genuineRows finiteGenuineValues
    rw [coupled_units_iff r (sample (finiteTest d W)) (scaledSample Q) Q (fun _ _ => rfl)]
    let e := Equiv.sumCongr (Equiv.refl (I → groupTests)) (compare hρ)
    apply coupled_equiv_iff r _ e _ _ _ _ (fun v => character ρ (σ v))
    · rintro (f | g) v
      · exact auxiliary_eq (globalSamples_regular r S d W) a t ν χ θ s hχ hθ σ f v
      · exact read_compare hρ g (σ v)
    · rintro f (u | g)
      · rfl
      · change (∑ k, finiteDistribution (c k) f * read (classicalTests hρ) (compare hρ g)
          (units (b k))) = ∑ k, finiteDistribution (c' k) f * read (genuine _) g (roots (b k))
        exact Finset.sum_congr rfl fun k _ => by
          unfold c'
          rw [read_compare, finiteDistribution_smul]
          ring
  rw [he, finiteGenuineValues, finite_genuine_iff r hW hz A hinj μ dt t p π c' a ν hu hν σ b hσ hb]
  simp only [c', Finsupp.smul_apply, smul_eq_mul, mul_comm (character ρ _ : ℂ)]

variable [∀ i, (dt i).IsHaarMeasure]
  (h : Interpolates (genuineRows r (sample (finiteTest d W)) a t ν σ)
    (finiteGenuineValues r hz A p c b))

include hW hinj hu hν hσ hb hχ hθ h in
theorem finite_compensation_iff (c' : H → LocalRow d W →₀ ℂ) :
    Interpolates (auxiliaryRows r (scaledSample Q) a t ν σ hρ χ θ s)
      (finiteAuxiliaryValues r hz A p c' b hρ) ↔
      ∀ w j, ∑ k with π k = j, (c' k w * (character ρ (b k) : ℂ) - c k w) *
        (weight (genuine _) (roots (b k)) : ℂ) = 0 := by
  have hg := (finite_genuine_iff r hW hz A hinj μ dt t p π c a ν hu hν σ b hσ hb).mp h
  have hK (i : I) : factors μ dt (realLambda ∘ a) t i ≠ 0 :=
    real_factor_ne_zero (μ i) (dt i) (t i) (a i)
  rw [finite_auxiliary_iff r hW hz A hinj μ dt t p π c' a ν hu hν σ b hσ hb hρ χ θ s hχ hθ Q]
  refine forall_congr' fun w => ?_
  rw [hg w, (weights_injective hz A hK).eq_iff, eq_comm, funext_iff]
  refine forall_congr' fun j => ?_
  unfold collect
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [sub_mul]

/-- Multiply the coefficient at each finite tuple by its prescribed local unit. -/
def twistMass (q : LocalRow d W → ℂˣ) (v : LocalRow d W →₀ ℂ) : LocalRow d W →₀ ℂ :=
  Finsupp.onFinset v.support (fun w => v w * (q w : ℂ)) fun w hw =>
    Finsupp.mem_support_iff.mpr fun he => hw (by rw [he, zero_mul])

omit [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] in
theorem twistMass_apply (q : LocalRow d W → ℂˣ) (v : LocalRow d W →₀ ℂ) (w : LocalRow d W) :
    twistMass q v w = v w * (q w : ℂ) := rfl

include hW hinj hu hν hσ hb hχ hθ h in
theorem finite_cancellation_iff (q : H → LocalRow d W → ℂˣ) :
    Interpolates (auxiliaryRows r (scaledSample Q) a t ν σ hρ χ θ s)
      (finiteAuxiliaryValues r hz A p (fun k => twistMass (q k) (c k)) b hρ) ↔
      ∀ w j, ∑ k with π k = j, c k w * (weight (genuine _) (roots (b k)) : ℂ) *
        ((q k w : ℂ) * (character ρ (b k) : ℂ) - 1) = 0 := by
  rw [finite_compensation_iff r hW hz A hinj μ dt t p π c a ν hu hν σ b hσ hb hρ χ θ s hχ hθ Q h]
  refine forall_congr' fun w => forall_congr' fun j => ?_
  apply iff_of_eq
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [twistMass_apply]; ring

include hW hinj hu hν hσ hb hχ hθ in
/-- Across all finite distributions the character product is detected at each lift and tuple. -/
theorem finite_all_iff (q : H → LocalRow d W → ℂˣ) :
    (∀ (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ),
      Interpolates (genuineRows r (sample (finiteTest d W)) a t ν σ)
          (finiteGenuineValues r hz A p c b) →
        Interpolates (auxiliaryRows r (scaledSample Q) a t ν σ hρ χ θ s)
          (finiteAuxiliaryValues r hz A p (fun k => twistMass (q k) (c k)) b hρ)) ↔
      ∀ k w, q k w * character ρ (b k) = 1 := by
  classical
  constructor
  · intro hAll k w
    let v : H → LocalRow d W →₀ ℂ := fun l => if l = k then Finsupp.single w 1 else 0
    obtain ⟨P, hP, _⟩ := existsUnique_finiteGenuine r hW hz A hinj μ dt t π v a ν hu hν σ b hσ hb
    have he := (finite_cancellation_iff r hW hz A hinj μ dt t P π v a ν hu hν σ b hσ hb
      hρ χ θ s hχ hθ Q hP q).mp (hAll P v hP) w (π k)
    rw [Finset.sum_eq_single_of_mem k (by simp) (fun l _ hl => by simp [v, hl])] at he
    simp only [v, ite_true, Finsupp.single_eq_same, one_mul] at he
    exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Units.ne_zero _)))
  · intro he P v hP
    refine (finite_cancellation_iff r hW hz A hinj μ dt t P π v a ν hu hν σ b hσ hb
      hρ χ θ s hχ hθ Q hP q).mpr fun w j => Finset.sum_eq_zero fun k _ => ?_
    rw [← Units.val_mul, he, Units.val_one, sub_self, mul_zero]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
