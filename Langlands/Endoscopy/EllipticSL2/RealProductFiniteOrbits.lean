import Langlands.Endoscopy.EllipticSL2.RealProductFiniteTests
import Langlands.Endoscopy.EllipticSL2.RealProductGlobalComparison
import Langlands.Endoscopy.EllipticSL2.RealProductFibres

/-! # Jordan products with finite distributions on the norm-one locus -/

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

include hW in
theorem finiteDistribution_mul_iff (p c : LocalRow d W →₀ ℂ) (a : ℂ) :
    (∀ f, finiteDistribution p f = finiteDistribution c f * a) ↔
      ∀ w, p w = c w * a := by
  have he : (∀ f, finiteDistribution p f = finiteDistribution c f * a) ↔ p = a • c := by
    rw [← (finiteDistribution_injective hW).eq_iff, funext_iff]
    exact forall_congr' fun f => by rw [finiteDistribution_smul, mul_comm a]
  rw [he, Finsupp.ext_iff]
  exact forall_congr' fun w => by rw [Finsupp.smul_apply, smul_eq_mul, mul_comm a]

/-- Weighted pushforward of a family of point masses along a finite map of indices. -/
def gather [Fintype H] [DecidableEq J] (π : H → J) (m : H → ℂ)
    (c : H → LocalRow d W →₀ ℂ) (j : J) : LocalRow d W →₀ ℂ :=
  ∑ k with π k = j, m k • c k

theorem gather_apply [Fintype H] [DecidableEq J] (π : H → J) (m : H → ℂ)
    (c : H → LocalRow d W →₀ ℂ) (j : J) (w : LocalRow d W) :
    gather π m c j w = collect π (fun k => c k w * m k) j := by
  unfold gather collect
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem finiteDistribution_gather [Fintype H] [DecidableEq J] (π : H → J) (m : H → ℂ)
    (c : H → LocalRow d W →₀ ℂ) (j : J) (f : SchwartzBruhat (Coordinates S)) :
    finiteDistribution (gather π m c j) f =
      collect π (fun k => finiteDistribution (c k) f * m k) j := by
  unfold gather collect finiteDistribution
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]

variable [Fintype I] [Nonempty I] [DecidableEq I] [Fintype J] [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (hinj : Function.Injective z)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i))) (t : I → ℝˣ)
  (p : J → (I → Bool) → LocalRow d W →₀ ℂ)

include hW hinj in
theorem finite_orbital_iff (L : I → ℂ) (c : J → LocalRow d W →₀ ℂ) :
    Interpolates (coupled r (sample (finiteTest d W)) (pairedRows (globalSamples r S d W)
      (regular μ dt L t (globalSamples r S d W))))
      (values fun f => Sum.elim
        (orbitalSum hz A fun j e => finiteDistribution (p j e) f)
        (distribution z fun j => finiteDistribution (c j) f)) ↔
      ∀ w, (fun j e => p j e w) = weights hz A (factors μ dt L t) (fun j => c j w) := by
  rw [coupled_orbital_iff r _ hW (sample_continuous _ finiteTest_continuous) hz A hinj
    μ dt L t (fun f j e => finiteDistribution (p j e) f) (fun f j => finiteDistribution (c j) f),
    and_iff_left (fun j => interpolate_finiteDistribution hW (c j))]
  constructor
  · intro h w
    funext j e
    exact (finiteDistribution_mul_iff hW (p j e) (c j) _).mp
      (fun f => congrFun (congrFun (h f) j) e) w
  · intro h f
    funext j e
    exact (finiteDistribution_mul_iff hW (p j e) (c j) _).mpr
      (fun w => congrFun (congrFun (h w) j) e) f

variable [Fintype H] [DecidableEq J] (π : H → J) (c : H → LocalRow d W →₀ ℂ) (a : I → ℝˣ)
  {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i x h, CompatibleOrbits (μ i) (dt i) (ν i x h))
  (σ : globalSamples r S d W → Pairs (radicands r d)) (b : H → Pairs (radicands r d))
  (hσ : ∀ v, project (genuine _) (roots (σ v)) = v.val)
  (hb : ∀ j, project (genuine _) (roots (b j)) = z (π j))

include hW hinj hu hν hσ hb in
theorem finite_genuine_iff :
    Interpolates (genuineRows r (sample (finiteTest d W)) a t ν σ)
      (values fun f => liftedValues (genuine _) (orbitalSum hz A fun j e => finiteDistribution (p j e) f)
        (roots ∘ b) (fun k => finiteDistribution (c k) f)) ↔
      ∀ w, (fun j e => p j e w) = weights hz A (factors μ dt (realLambda ∘ a) t)
        (collect π fun k => c k w * (weight (genuine _) (roots (b k)) : ℂ)) := by
  let m := fun k => (weight (genuine _) (roots (b k)) : ℂ)
  let e := Equiv.sumCongr (Equiv.refl (I → groupTests)) (transport (genuine (radicands r d)))
  unfold genuineRows
  refine (coupled_equiv_iff r _ e (pairedRows _ (regular μ dt (realLambda ∘ a) t _)) _
    (fun f => Sum.elim (orbitalSum hz A fun j u => finiteDistribution (p j u) f)
      (distribution z fun j => finiteDistribution (gather π m c j) f)) _
    (fun v => weight (genuine _) (roots (σ v))) ?_ ?_).trans ?_
  · rintro (f | g) v
    · exact root_eq (globalSamples_regular r S d W) a t ν μ dt hu hν (roots ∘ σ) hσ f v
    · change read (genuine _) (transport (genuine _) g) (roots (σ v)) = ev g v.val * _
      rw [read_transport, hσ]
  · rintro f (u | g)
    · rfl
    · change (∑ k, finiteDistribution (c k) f * read (genuine _) (transport (genuine _) g)
        (roots (b k))) = distribution z (fun j => finiteDistribution (gather π m c j) f) g
      simp_rw [finiteDistribution_gather]
      rw [← distribution_collect π]
      exact Finset.sum_congr rfl fun k _ => by
        rw [read_transport, hb, mul_comm (ev g (z (π k))), mul_assoc]
        rfl
  · rw [finite_orbital_iff r hW hz A hinj μ dt t p (realLambda ∘ a) (gather π m c)]
    simp_rw [gather_apply]
    rfl

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
