import Langlands.Covering.KazhdanPatterson.KPChamberLimit
import Langlands.Covering.KazhdanPatterson.KPLeviChamberComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Exponential chamber weights and the relative scalar identity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape)
open Filter _root_.Topology
open scoped Classical

variable {r n : ℕ} {c : ℤ} (B : BlockShape r) {F : Type} [Field F] [CharZero F]
local notation "I" => Fin B.length

/-- The coefficient includes the logarithm and the root multiplicity.
The coroot evaluates on the chosen direction by a coordinate difference. -/
def exponentialFactors (a : RootFactors B F) (z : I → ℂ) (t : ℂ) : RootFactors B F :=
  fun Z U i j => Complex.exp (t * ((z i - z j) * a Z U i j))

/-- Directional chamber weight at the origin. -/
def chamberWeight (a : RootFactors B F) (z : I → ℂ) (x : B.Levi F) : ℂ :=
  limUnder (𝓝[≠] (0 : ℂ)) (fun t => chamberValue B (exponentialFactors B a z t)
    (fun i => t * z i) x)

theorem tendsto_chamberWeight (a : RootFactors B F) {z : I → ℂ} (hz : Function.Injective z)
    (x : B.Levi F) :
    Tendsto (fun t : ℂ => chamberValue B (exponentialFactors B a z t) (fun i => t * z i) x)
      (𝓝[≠] 0) (𝓝 (chamberWeight B a z x)) := by
  let Z := semisimpleCentralizer B x
  let U := unipotentOrbit B x
  let d := fun i j => if hasBlock B Z i j then (z i - z j) * a Z U i j else 0
  let w := fun t i j => if hasBlock B Z i j then exponentialFactors B a z t Z U i j else 1
  have hw : Chambers.HasPairDeriv w d := by
    intro i j
    by_cases h : hasBlock B Z i j
    · simp only [d, w, h, ite_true, exponentialFactors, zero_mul, Complex.exp_zero, true_and]
      simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const ((z i - z j) * a Z U i j)).cexp)
    · simp only [d, w, h, ite_false, true_and]
      exact hasDerivAt_const _ _
  obtain ⟨v, hv⟩ := Chambers.chamberSum_limits hz d
  have ht := hv w hw
  unfold chamberWeight
  exact ht.limUnder_eq.symm ▸ ht

variable [NeZero n]

/-- One choice of scalar works simultaneously as the coefficients, including
those arising from a varying central parameter, change. -/
theorem exists_chamberWeight_translate (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F} (hx : KPPrimaryLevi B x) (i : I) :
    ∃ b : relativeRoots B i n F, ∀ (a : RootFactors B F) (z : I → ℂ), Function.Injective z →
      ∀ u : relativeRoots B i n F, chamberWeight B a z (translate B x u.val) =
        if u = b then chamberWeight B a z (x ^ n) else 0 := by
  obtain ⟨b, hb⟩ := exists_chamber_translate B hζ h1 hx i
  refine ⟨b, fun a z hz u => ?_⟩
  have he : ∀ᶠ t : ℂ in 𝓝[≠] 0, Function.Injective (fun i => t * z i) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun _ _ h => hz (mul_left_cancel₀ (show t ≠ 0 from ht) h)
  have hl := tendsto_chamberWeight B a hz (translate B x u.val)
  split
  · rename_i hu
    apply tendsto_nhds_unique hl
    refine (tendsto_chamberWeight B a hz (x ^ n)).congr' ?_
    exact he.mono fun t ht => ((hb (exponentialFactors B a z t) _ ht u).trans (ite_eq_left hu)).symm
  · rename_i hu
    apply tendsto_nhds_unique hl
    refine tendsto_const_nhds.congr' ?_
    exact he.mono fun t ht => ((hb (exponentialFactors B a z t) _ ht u).trans (ite_eq_right hu)).symm

theorem chamberWeight_sum (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F} (hx : KPPrimaryLevi B x) (i : I)
    (a : RootFactors B F) {z : I → ℂ} (hz : Function.Injective z) :
    ∑' b : relativeRoots B i n F, chamberWeight B a z (translate B x b.val) =
      chamberWeight B a z (x ^ n) := by
  obtain ⟨b, hb⟩ := exists_chamberWeight_translate B hζ h1 hx i
  simp_rw [hb a z hz]
  exact (hasSum_ite_eq b (chamberWeight B a z (x ^ n))).tsum_eq

/-- An intermediate Levi has one independent relative scalar quotient per factor. -/
theorem chamberWeight_product_sum {J : Type} [Fintype J] {d : J → ℕ}
    (P : ∀ j, BlockShape (d j)) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : ∀ j, KPMezoAssumptionOne n (d j) c) (x : ∀ j, (P j).Levi F)
    (hx : ∀ j, KPPrimaryLevi (P j) (x j)) (i : ∀ j, Fin (P j).length)
    (a : ∀ j, RootFactors (P j) F) (z : ∀ j, Fin (P j).length → ℂ)
    (hz : ∀ j, Function.Injective (z j)) :
    ∑' b : ∀ j, relativeRoots (P j) (i j) n F,
      ∏ j, chamberWeight (P j) (a j) (z j) (translate (P j) (x j) (b j).val) =
      ∏ j, chamberWeight (P j) (a j) (z j) (x j ^ n) := by
  let : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
  let f := fun j (b : relativeRoots (P j) (i j) n F) =>
    chamberWeight (P j) (a j) (z j) (translate (P j) (x j) b.val)
  rw [tsum_fintype, ← Fintype.prod_sum f]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj := chamberWeight_sum (P j) hζ (h1 j) (hx j) (i j) (a j) (hz j)
  rw [tsum_fintype] at hj
  exact hj

end Langlands.KazhdanPatterson.KPLeviClass
