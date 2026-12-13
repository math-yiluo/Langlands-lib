import Langlands.Geometry.FormalGroup.CartierPointProjection
import Langlands.Geometry.FormalGroup.CartierSeriesDetection

/-! # Norms of points valued in Cartier series -/

noncomputable section

open WithConv Coalgebra
open scoped TensorProduct

universe u
namespace Langlands.DieudonneCovectors.CartierSeries

open GroupScheme.Cartier.FiniteDual ArtinHasse

variable {p : ℕ} [Fact p.Prime] {k A : Type u} [Field k]
    [CommRing A] [Bialgebra k A] [Coalgebra.IsCocomm k A]

local notation "D" => Dual k A
local notation "P" => WithConv (A →ₐ[k] C p k)

/-- The selected coefficient of the point is fixed by all weights in a
convolution product equal to the identity over an extension field. -/
def HasTrivialPointNorms (a : P) (K : Type u) [Field K] [Algebra k K] [Algebra k (C p K)]
    [IsScalarTower k K (C p K)] : Prop :=
  ∀ s : ℚ, 0 < s → s < p → Allowed p s → (∀ i, s ≠ mesh p i) →
    ∃ d : ℕ, IsUnit (d : k) ∧ ∃ v : Fin d → WithConv (A →ₐ[k] C p K), (∏ i, v i) = 1 ∧
      ∀ i, ∃ w : ℚ → K, w 0 = 1 ∧ w s = 1 ∧
        ∀ x t, coeff ((v i).ofConv x) t = w t * algebraMap k K (coeff (a.ofConv x) t)

variable {K : Type u} [Field K] [Algebra k K]
local notation "E" => WithConv (A →ₗ[k] K)
local notation "PK" => WithConv (A →ₐ[k] C p K)

private def extendDual : D →+* E := (Algebra.ofId k K).convPostcomp.toRingHom

omit [Coalgebra.IsCocomm k A] in
private theorem extendDual_apply (a : D) (x : A) :
    (extendDual a : E) x = algebraMap k K (a x) := rfl

omit [Coalgebra.IsCocomm k A] in
private theorem splitDual : ∃ l : E →+ D, (∀ a b, l (extendDual a * b) = a * l b) ∧
    ∀ a, l (extendDual a) = a := by
  obtain ⟨g, hg⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k K).injective)
  let l : E →+ D := {
    toFun := fun b => toConv (g.comp b.ofConv)
    map_zero' := by apply WithConv.ext; ext; simp
    map_add' := by intros; apply WithConv.ext; ext; simp }
  have el (b : E) (x : A) : l b x = g (b x) := rfl
  refine ⟨l, ?_, ?_⟩
  · intro a b
    apply WithConv.ext
    apply LinearMap.ext
    intro x
    rw [el, (Coalgebra.Repr.arbitrary k x).convMul_apply, (Coalgebra.Repr.arbitrary k x).convMul_apply,
      map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [extendDual_apply, ← Algebra.smul_def, map_smul, smul_eq_mul, el]
  intro a
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  exact LinearMap.congr_fun hg (a x)

variable [Algebra k (C p K)]

private def Realizes (u : C p E) (φ : PK) : Prop :=
  ∀ x t, coeff u t x = coeff (φ.ofConv x) t

omit [Fact p.Prime] in
private theorem Realizes.mul {u v : C p E} {φ ψ : PK} (hu : Realizes u φ) (hv : Realizes v ψ) :
    Realizes (u*v) (φ*ψ) := by
  intro x t
  by_cases h : t < p
  · let s := (finite_pairs u v t).toFinset
    rw [coeff_mul _ _ h, finsum_eq_sum_of_support_subset _ (s := s) (by
      intro i hi
      exact ((finite_pairs u v t).mem_toFinset).mpr ⟨left_ne_zero_of_mul hi, right_ne_zero_of_mul hi⟩),
      AlgHom.convMul_apply, WithConv.ofConv_sum, LinearMap.sum_apply]
    simp only [LinearMap.convMul_apply]
    generalize comul (R := k) x = z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, Algebra.TensorProduct.lift_tmul,
        hu a, hv b]
      rw [coeff_mul _ _ h]
      symm
      apply finsum_eq_sum_of_support_subset
      intro i hi
      apply ((finite_pairs u v t).mem_toFinset).mpr
      change coeff (φ.ofConv a) i * coeff (ψ.ofConv b) (t-i) ≠ 0 at hi
      rw [← hu, ← hv] at hi
      constructor
      · intro he; rw [he] at hi; exact left_ne_zero_of_mul hi rfl
      · intro he; rw [he] at hi; exact right_ne_zero_of_mul hi rfl
    | add z z' hz hz' => simp only [map_add, coeff_add, Finset.sum_add_distrib, hz, hz']
  rw [coeff_of_ge _ (le_of_not_gt h), coeff_of_ge _ (le_of_not_gt h)]; rfl

variable [IsScalarTower k K (C p K)]

private theorem realizes_one : Realizes (1 : C p E) (1 : PK) := by
  intro x t
  rw [coeff_one, AlgHom.convOne_apply, IsScalarTower.algebraMap_apply k K (C p K), coeff_algebraMap]
  split <;> rfl

private theorem product_one {d : ℕ} (u : Fin d → C p E) (v : Fin d → PK)
    (he : ∀ i, Realizes (u i) (v i)) (hv : ∏ i, v i = 1) : ∏ i, u i = 1 := by
  have hp (s : Finset (Fin d)) : Realizes (∏ i ∈ s, u i) (∏ i ∈ s, v i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (realizes_one (p := p) (A := A) (K := K) (k := k))
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi]; exact (he i).mul ih
  have hr := hp Finset.univ
  rw [hv] at hr
  apply ext
  intro q
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  exact (hr x q).trans (realizes_one x q).symm

variable [Module.Finite k A]

omit [Fact p.Prime] [Algebra k (C p K)] [IsScalarTower k K (C p K)] [Module.Finite k A] in
private theorem weighted_series (x : C p D) (w : ℚ → K) :
    ∃ y : C p E, ∀ t, coeff y t = algebraMap K E (w t) * extendDual (coeff x t) := by
  refine ⟨ofCoeff p (fun t => algebraMap K E (w t) * extendDual (coeff x t)) ?_ ?_, ?_⟩
  · apply (support_pwo x).mono
    intro q h he
    change coeff x (OrderDual.ofDual q) = 0 at he
    exact h (by dsimp; rw [he, map_zero, mul_zero])
  · intro t h
    apply allowed_of_ne (x := x)
    intro he
    exact h (by rw [he, map_zero, mul_zero])
  intro t
  rw [coeff_ofCoeff]
  split
  · rfl
  · rename_i h; rw [coeff_of_ge _ (le_of_not_gt h), map_zero, mul_zero]

private theorem HasTrivialPointNorms.series {a : P} (hn : HasTrivialPointNorms a K) :
    HasTrivialNorms (pointSeries a.ofConv) (extendDual (K := K)) := by
  intro s hs hp ha hne
  obtain ⟨d, hd, v, hv, hw⟩ := hn s hs hp ha hne
  choose w hw₀ hws hw using hw
  choose u hu using fun i => weighted_series (pointSeries a.ofConv) (w i)
  refine ⟨d, by simpa using hd.map (algebraMap k E), u, product_one u v ?_ hv, ?_⟩
  · intro i x t
    rw [hu, ← Algebra.smul_def, hw, ← coeff_pointSeries]
    rfl
  intro i
  exact ⟨fun t => algebraMap K E (w i t), by simp [hw₀], by simp [hws], hu i⟩

variable [CharP k p] [PerfectRing k p]

theorem eq_one_of_projectPoint_eq_zero (a : P) (ha) (hz : projectPoint a ha = 0)
    (hn : HasTrivialPointNorms a K) : a = 1 := by
  obtain ⟨l, hl, hf⟩ := splitDual (A := A) (k := k) (K := K)
  apply WithConv.ext
  apply pointSeries_injective
  rw [pointSeries_one]
  let : CharP D p := bialgebraCharP p k D
  exact ha.eq_one_of_project_eq_zero (congrArg Subtype.val hz) _ l hl hf hn.series

end Langlands.DieudonneCovectors.CartierSeries
