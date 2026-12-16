import Langlands.Covering.KazhdanPatterson.KPLeviGeometricComparison
import Langlands.KTheory.NumberFieldHilbertSymbol

/-! # Splitting relative scalars over a finite family of local Levi factors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape)
open scoped Classical

variable {r n : ℕ} {K : Type} [Field K] {B : BlockShape r}

/-- Each local factor uses a list of small blocks with a pivot. Real functions
modulo constants are determined freely by the differences from these pivots. -/
structure ScalarSplitting (B : BlockShape r) where
  length : ℕ
  rank : Fin length → ℕ
  P : ∀ j, BlockShape (rank j)
  pivot : ∀ j, Fin (P j).length
  block : ∀ j, Fin (P j).length → Fin B.length
  size_eq : ∀ j k, B.size (block j k) = (P j).size k
  spans : ∀ d : ∀ j, Fin (P j).length → ℝ, (∀ j, d j (pivot j) = 0) →
    ∃ f : Fin B.length → ℝ, ∀ j k, f (block j k) - f (block j (pivot j)) = d j k
  ker : ∀ f : Fin B.length → ℝ, (∀ j k, f (block j k) = f (block j (pivot j))) →
    ∀ a b, f a = f b

namespace ScalarSplitting
variable (S : ScalarSplitting B)
local notation "J" => Fin S.length
local notation "I" => Fin B.length
abbrev Edge := Σ j, Fin (S.P j).length

/-- Real surjectivity produces multiplicative solutions over any commutative group.
For a single nonpivot coordinate, mark the level set of its endpoint. -/
theorem solve {A : Type*} [CommGroup A] (u : ∀ j, Fin (S.P j).length → A)
    (hu : ∀ j, u j (S.pivot j) = 1) :
    ∃ v : I → A, ∀ j k, v (S.block j k) / v (S.block j (S.pivot j)) = u j k := by
  let d := fun (a : S.Edge) (j : J) (k : Fin (S.P j).length) =>
    if (⟨j,k⟩ : S.Edge) = a ∧ k ≠ S.pivot j then (1 : ℝ) else 0
  choose f hf using fun a : S.Edge => S.spans (d a) (by simp [d])
  let w := fun (a : S.Edge) (i : I) =>
    if f a i = f a (S.block a.1 a.2) then u a.1 a.2 else 1
  refine ⟨fun i => ∏ a : S.Edge, w a i, fun j k => ?_⟩
  by_cases hk : k = S.pivot j
  · rw [hk, div_self', hu]
  rw [← Finset.prod_div_distrib, Finset.prod_eq_single (⟨j,k⟩ : S.Edge)]
  · have hne : f ⟨j,k⟩ (S.block j (S.pivot j)) ≠ f ⟨j,k⟩ (S.block j k) := by
      intro h
      have he := hf ⟨j,k⟩ j k
      simp [h, d, hk] at he
    simp [w, hne]
  · intro a _ ha
    have he := hf a j k
    simp only [d, ite_eq_right (show ¬ ((⟨j,k⟩ : S.Edge) = a ∧ k ≠ S.pivot j) from
      fun h => ha h.1.symm)] at he
    have hw : w a (S.block j k) = w a (S.block j (S.pivot j)) := by
      simp only [w, sub_eq_zero.mp he]
    rw [hw, div_self']
  · simp

variable {F : Fin S.length → Type} [∀ j, Field (F j)]
  (e : ∀ j, rootsOfUnity n K ≃* rootsOfUnity n (F j)) (i : Fin B.length)

abbrev LocalRoots (n : ℕ) (F : J → Type) [∀ j, Field (F j)] :=
  ∀ j, relativeRoots (S.P j) (S.pivot j) n (F j)

/-- Restrict a rational tuple to each local factor and normalize at its pivot. -/
def restrict (b : relativeRoots B i n K) (j : J) : relativeRoots (S.P j) (S.pivot j) n (F j) :=
  ⟨fun k => e j (b.val (S.block j k) / b.val (S.block j (S.pivot j))), by
    simp only [div_self', map_one]⟩

theorem restrict_injective : Function.Injective (S.restrict e i) := by
  intro a b hab
  let z := fun k => a.val k / b.val k
  have hz (j : J) (k : Fin (S.P j).length) : z (S.block j k) = z (S.block j (S.pivot j)) := by
    have h := congrFun (congrArg Subtype.val (congrFun hab j)) k
    dsimp only [restrict] at h
    apply div_eq_div_iff_mul_eq_mul.mpr
    rw [mul_comm (a.val (S.block j (S.pivot j)))]
    exact div_eq_div_iff_mul_eq_mul.mp ((e j).injective h)
  let φ := fun x : rootsOfUnity n K => if x = 1 then (0 : ℝ) else 1
  have hc := S.ker (φ ∘ z) (fun j k => congrArg φ (hz j k))
  apply Subtype.ext
  funext k
  have he := hc k i
  simp only [Function.comp_apply, φ, z, a.property, b.property, div_self'] at he
  by_contra hne
  rw [ite_eq_right (mt div_eq_one.mp hne)] at he
  exact one_ne_zero he

theorem restrict_surjective : Function.Surjective (S.restrict e i) := by
  intro u
  obtain ⟨v,hv⟩ := S.solve (fun j k => (e j).symm ((u j).val k))
    (fun j => by rw [(u j).property, map_one])
  refine ⟨⟨fun k => v k / v i, div_self' _⟩, ?_⟩
  funext j
  apply Subtype.ext
  funext k
  dsimp only [restrict]
  rw [div_div_div_cancel_right, hv, MulEquiv.apply_symm_apply]

def rootEquiv : relativeRoots B i n K ≃ S.LocalRoots n F :=
  Equiv.ofBijective (S.restrict e i) ⟨S.restrict_injective e i, S.restrict_surjective e i⟩

variable [NeZero n]

theorem tsum_restrict (f : ∀ j, relativeRoots (S.P j) (S.pivot j) n (F j) → ℂ) :
    ∑' b : relativeRoots B i n K, ∏ j, f j (S.restrict e i b j) = ∏ j, ∑' a, f j a := by
  let : ∀ j, Fintype (rootsOfUnity n (F j)) := fun _ => Fintype.ofFinite _
  calc
    _ = ∑' a : S.LocalRoots n F, ∏ j, f j (a j) :=
      (S.rootEquiv e i).tsum_eq (fun a => ∏ j, f j (a j))
    _ = _ := by
      simp only [tsum_fintype]
      exact (Fintype.prod_sum f).symm

/-- A product of factors unchanged by diagonal translation on each list can be
summed using the unnormalized global block entries in the local fields. -/
theorem tsum_localize (ι : ∀ j, K →+* F j) (hζ : (primitiveRoots n K).Nonempty)
    (f : ∀ j, (Fin (S.P j).length → rootsOfUnity n (F j)) → ℂ)
    (hf : ∀ j a z, f j (fun k => a k / z) = f j a) :
    ∑' b : relativeRoots B i n K, ∏ j, f j (fun k =>
        KTheory.rootsOfUnityEquivOfRingHom (ι j) hζ (b.val (S.block j k))) =
      ∏ j, ∑' a : relativeRoots (S.P j) (S.pivot j) n (F j), f j a.val := by
  let E := fun j => KTheory.rootsOfUnityEquivOfRingHom (ι j) hζ
  rw [← S.tsum_restrict E i (fun j a => f j a.val)]
  refine tsum_congr fun b => Finset.prod_congr rfl fun j _ => ?_
  simp only [restrict, map_div]
  exact (hf j (fun k => E j (b.val (S.block j k))) (E j (b.val (S.block j (S.pivot j))))).symm

end ScalarSplitting
end Langlands.KazhdanPatterson.KPLeviClass
