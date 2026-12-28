import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticCompensation
import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticChi

/-! # Independent lift signs in the quadratic χ-data comparison -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups Topology
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
attribute [local instance high] torusTopology
attribute [local instance] quadraticNumberField
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  (r : I ↪ RealPlace K) {S T : Finset (FinitePlace K)} {d : K} {W : Set (Coordinates S)}
  [Fact (¬ IsSquare d)] [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (ξ : HeckeCharacter (Extension d))
  (hχ : ∀ i, IsChi (radicands r d i) (quadraticReal r d ξ i))
  [Fintype I] [Nonempty I] [Fintype H] [DecidableEq J]
  (π : H → J) (x : H → (Extension d)ˣ)
  {U : Set (Scalars T)} (hU : U ∈ 𝓝 (finiteScalars T 1))

/-- Change signs independently on the target indices, before collecting fibres. -/
def quadraticSigns (e : H → Bool) (c : H → LocalRow d W →₀ ℂ) (k : H) :=
  if e k then -c k else c k

omit [Fact (¬ IsSquare d)] [Fintype H] in
theorem quadraticSigns_twice (e : H → Bool) (c : H → LocalRow d W →₀ ℂ) :
    quadraticSigns e (quadraticSigns e c) = c := by
  funext k
  cases he : e k <;> simp [quadraticSigns, he]

omit [Fact (¬ IsSquare d)] in
theorem quadraticSigns_finite (c : H → LocalRow d W →₀ ℂ) :
    (Set.range fun e => quadraticSigns e c).Finite := by
  classical
  exact Set.finite_range _

omit [Nonempty I] in
theorem quadraticTotals_signs (b : H → Kˣ) (e : H → Bool)
    (he : ∀ k, quadraticComplement r d ξ (scalarUnits d (b k)) = if e k then -1 else 1)
    (c : H → LocalRow d W →₀ ℂ) :
    quadraticTotals r ξ π (fun k => x k * scalarUnits d (b k)) c =
      quadraticTotals r ξ π x (quadraticSigns e c) := by
  funext w
  unfold quadraticTotals
  congr 1
  funext k
  cases hk : e k <;> simp [quadraticComplement_mul, he, quadraticSigns, hk, div_neg, neg_div]

include hχ hU in
/-- Testing all allowed lifts is a finite test on sign patterns. -/
theorem quadraticChi_patterns_iff (P : (LocalRow d W → J → ℂ) → Prop)
    (B : Set (H → LocalRow d W →₀ ℂ)) :
    (∀ b : H → Kˣ, (∀ k, finiteScalars T (b k) ∈ U) →
      ∃ c ∈ B, P (quadraticTotals r ξ π (fun k => x k * scalarUnits d (b k)) c)) ↔
    ∀ e : H → Bool, ∃ c ∈ B, P (quadraticTotals r ξ π x (quadraticSigns e c)) := by
  have h1 : quadraticComplement r d ξ 1 = 1 := by
    have he := quadraticComplement_mul r d ξ 1 1
    rw [one_mul] at he
    exact mul_eq_left.mp he.symm
  constructor
  · intro hall e
    obtain ⟨a, ha, hflip⟩ := quadraticChi_flip r d ξ hχ hU
    let b (k : H) := if e k then a else 1
    have hb (k : H) : finiteScalars T (b k) ∈ U := by
      unfold b
      split
      · exact ha
      · exact mem_of_mem_nhds hU
    have he (k : H) :
        quadraticComplement r d ξ (scalarUnits d (b k)) = if e k then -1 else 1 := by
      cases hk : e k
      · simp [b, hk, h1]
      · simp [b, hk, hflip]
    obtain ⟨c, hc, hp⟩ := hall b hb
    rw [quadraticTotals_signs r ξ π x b e he] at hp
    exact ⟨c, hc, hp⟩
  · intro hall b hb
    have hsign (k : H) :
        ∃ t : Bool, quadraticComplement r d ξ (scalarUnits d (b k)) = if t then -1 else 1 := by
      have hmem := Set.mem_image_of_mem (fun a => quadraticComplement r d ξ (1 * scalarUnits d a))
        (show b k ∈ {a | finiteScalars T a ∈ U} from hb k)
      rw [quadraticChi_values r d ξ hχ hU, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      simp only [one_mul, h1] at hmem
      exact hmem.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    choose e he using hsign
    obtain ⟨c, hc, hp⟩ := hall e
    exact ⟨c, hc, by rwa [quadraticTotals_signs r ξ π x b e he]⟩

omit [Nonempty I] in
theorem quadraticTotals_injective (hπ : Function.Injective π) :
    Function.Injective (quadraticTotals (W := W) r ξ π x) := by
  have hs (v : H → ℂ) (k : H) : collect π v (π k) = v k := by
    unfold collect
    exact Finset.sum_eq_single_of_mem k (by simp) fun l hl hne =>
      False.elim (hne (hπ (Finset.mem_filter.mp hl).2))
  intro c c' he
  funext k
  apply Finsupp.ext
  intro w
  have hw := congrFun (congrFun he w) (π k)
  unfold quadraticTotals at hw
  rw [hs, hs, div_left_inj' (Units.ne_zero _)] at hw
  exact hw

variable [DecidableEq I] [Fintype J]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0) (A : Measures hz)
  (hx : ∀ k, atReal r (hilbertMap d (x k)) = z (π k))
  (hW : IsOpen W) (hinj : Function.Injective z)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i y h, CompatibleOrbits (μ i) (dt i) (ν i y h))
  (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ) (s : I → ℝˣ)
  (X : globalSamples r S d W → (Extension d)ˣ)
  (hX : ∀ v, atReal r (hilbertMap d (X v)) = v.val)
  (w₀ : FinitePoints d S) (hw₀ : localCoords w₀ ∈ W)
  (hθ : ∀ v, quadraticComplement r d ξ (X v) ^ 2 = ∏ i, θ i (v.val i))
  (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (B : Set (H → LocalRow d W →₀ ℂ))

include hχ hU hx hW hinj hu hν hX hw₀ hθ in
theorem quadraticChi_choices_iff :
    (∀ b : H → Kˣ, (∀ k, finiteScalars T (b k) ∈ U) → ∃ c ∈ B, ∃ Q : Row d W → ℂˣ,
      Interpolates (auxiliaryRows r (scaledSample Q) a t ν (principalPairs r ∘ X)
        (smoothQuadraticReal r d ξ) (quadraticReal r d ξ) (fun i => (θ i).toMonoidHom) s)
        (finiteAuxiliaryValues r hz A p c
          (principalPairs r ∘ fun k => x k * scalarUnits d (b k)) (smoothQuadraticReal r d ξ))) ↔
    ∀ e : H → Bool, ∃ c ∈ B, ∀ w, (fun j ε => p j ε w) =
      weights hz A (factors μ dt (realLambda ∘ a) t) (quadraticTotals r ξ π x (quadraticSigns e c) w) := by
  have hlocal : ∀ i y, rootParameter (quadraticReal r d ξ i) y *
      θ i (hilbertMap (radicands r d i) y) = 1 := by
    rw [(quadraticChi_comparison_iff r d ξ hχ w₀ (hW.mem_nhds hw₀) X hX θ).mp hθ]
    exact quadraticTorus_parameter r d ξ hχ
  let P (m : LocalRow d W → J → ℂ) := ∀ w, (fun j ε => p j ε w) =
    weights hz A (factors μ dt (realLambda ∘ a) t) (m w)
  refine Iff.trans ?_ (quadraticChi_patterns_iff r ξ hχ π x hU P B)
  refine forall_congr' fun b => imp_congr_right fun _ => ?_
  refine exists_congr fun c => and_congr_right fun _ => ?_
  have hy (k : H) : atReal r (hilbertMap d (x k * scalarUnits d (b k))) = z (π k) := by
    rw [map_mul, hilbertMap_scalarUnits, mul_one, hx]
  have hQ := quadratic_auxiliary_iff r ξ π _ c hy hz A hW hinj μ dt a t ν hu hν
    (quadraticReal r d ξ) (fun i => (θ i).toMonoidHom) s hχ hlocal X hX p
  exact ⟨by rintro ⟨Q, h⟩; exact (hQ Q).mp h, fun h => ⟨1, (hQ 1).mpr h⟩⟩

variable [∀ i, (dt i).IsHaarMeasure]

include hχ hU hx hW hinj hu hν hX hw₀ hθ in
theorem quadraticChi_orbit_iff (hπ : Function.Injective π) (c₀ : H → LocalRow d W →₀ ℂ)
    (hp : ∀ w, (fun j ε => p j ε w) =
      weights hz A (factors μ dt (realLambda ∘ a) t) (quadraticTotals r ξ π x c₀ w)) :
    (∀ b : H → Kˣ, (∀ k, finiteScalars T (b k) ∈ U) → ∃ c ∈ B, ∃ Q : Row d W → ℂˣ,
      Interpolates (auxiliaryRows r (scaledSample Q) a t ν (principalPairs r ∘ X)
        (smoothQuadraticReal r d ξ) (quadraticReal r d ξ) (fun i => (θ i).toMonoidHom) s)
        (finiteAuxiliaryValues r hz A p c
          (principalPairs r ∘ fun k => x k * scalarUnits d (b k)) (smoothQuadraticReal r d ξ))) ↔
    (Set.range fun e => quadraticSigns e c₀) ⊆ B := by
  rw [quadraticChi_choices_iff r ξ hχ π x hU hz A hx hW hinj μ dt a t ν hu hν θ s X hX w₀ hw₀ hθ p B]
  constructor
  · rintro hall _ ⟨e, rfl⟩
    obtain ⟨c, hc, he⟩ := hall e
    have h : quadraticSigns e c = c₀ := by
      apply quadraticTotals_injective r ξ π x hπ
      funext w
      exact weights_injective hz A (fun i => real_factor_ne_zero (μ i) (dt i) (t i) (a i))
        ((he w).symm.trans (hp w))
    change quadraticSigns e c₀ ∈ B
    rwa [← h, quadraticSigns_twice]
  · intro hall e
    exact ⟨_, hall ⟨e, rfl⟩, by rw [quadraticSigns_twice]; exact hp⟩

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
