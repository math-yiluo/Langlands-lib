import Langlands.Shimura.Satake.ChartCartan
import Langlands.Shimura.Satake.TriangularMinors

/-! # The dominance order and triangularity for an unramified chart

This file defines the dominance order `dominanceLe` on the cocharacter lattice of an unramified
chart: at every place the suffix sums of `λ` are at least those of `μ`, with equal totals and
equal multiplier exponents. It is a partial order (`dominanceLe_refl`, `dominanceLe_trans`,
`dominanceLe_antisymm`). Only finitely many dominant cocharacters lie below a given one
(`finite_dominant_le`), and the Iwasawa valuation of every point `k λ(p)` with `k` in the level
lies below the dominant `λ` (`chartValuation_dominanceLe`).
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped NumberField TensorProduct Valued WithZero

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Langlands.Shimura.KottwitzUnramified.Satake

open Langlands.Global.AdelicFunctoriality SatakeAlgebra

attribute [local instance] Fintype.ofFinite

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

local notation "Places" => FinitePlacesAbove K p
local notation "ChartMatrices" => MatrixProduct K p n
local notation "Λc" => localCocharacters E K p n

section Order

variable (E K p n) in
/-- The dominance order: `λ ≤ μ` when at every place the sums of the last `j` exponents of `λ`
are at least those of `μ`, the totals agree, and the multiplier exponents agree. -/
def dominanceLe (l μ : Λc) : Prop :=
  (∀ w : Places, ∀ j ≤ n, suffixSum (μ.1.1 w) j ≤ suffixSum (l.1.1 w) j) ∧
    (∀ w : Places, ∑ i, l.1.1 w i = ∑ i, μ.1.1 w i) ∧ l.1.2 = μ.1.2

theorem dominanceLe_refl (l : Λc) : dominanceLe E K p n l l :=
  ⟨fun _ _ _ => le_rfl, fun _ => rfl, rfl⟩

theorem dominanceLe_trans (a b c : Λc) (hab : dominanceLe E K p n a b)
    (hbc : dominanceLe E K p n b c) : dominanceLe E K p n a c :=
  ⟨fun w j hj => (hbc.1 w j hj).trans (hab.1 w j hj), fun w => (hab.2.1 w).trans (hbc.2.1 w),
    hab.2.2.trans hbc.2.2⟩

theorem suffixSum_succ (f : Fin n → ℤ) (i : Fin n) :
    suffixSum f (n - i) = f i + suffixSum f (n - (i + 1)) := by
  classical
  unfold suffixSum
  have hi := i.isLt
  have hset : Finset.univ.filter (fun x : Fin n => n - (n - i) ≤ (x : ℕ)) =
      insert i (Finset.univ.filter (fun x : Fin n => n - (n - (i + 1)) ≤ (x : ℕ))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases hx : x = i
      · exact Or.inl hx
      · right
        have : (x : ℕ) ≠ i := fun e => hx (Fin.ext e)
        omega
    · rintro (h | h)
      · rw [h]
        omega
      · omega
  rw [hset, Finset.sum_insert]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  omega

theorem eq_of_suffixSum_eq {f g : Fin n → ℤ} (h : ∀ j ≤ n, suffixSum f j = suffixSum g j) :
    f = g := by
  funext i
  have h1 := suffixSum_succ f i
  have h2 := suffixSum_succ g i
  rw [h (n - i) (by omega), h (n - (i + 1)) (by omega)] at h1
  linarith

theorem dominanceLe_antisymm (a b : Λc) (hab : dominanceLe E K p n a b)
    (hba : dominanceLe E K p n b a) : a = b := by
  apply Subtype.ext
  refine Prod.ext (funext fun w => eq_of_suffixSum_eq fun j hj =>
    le_antisymm (hba.1 w j hj) (hab.1 w j hj)) hab.2.2

end Order

section Finite

theorem antitone_of_steps {f : Fin n → ℤ}
    (h : ∀ (k : Fin n) (hk : (k : ℕ) + 1 < n), f ⟨k + 1, hk⟩ ≤ f k) : Antitone f := by
  intro a b hab
  have hab' : (a : ℕ) ≤ b := hab
  obtain ⟨d, hd⟩ : ∃ d, (b : ℕ) = a + d := ⟨b - a, by omega⟩
  induction d generalizing b with
  | zero =>
    have : b = a := Fin.ext (by omega)
    rw [this]
  | succ d ih =>
    have hb' : (a : ℕ) + d < n := by have := b.isLt; omega
    have h1 : f ⟨a + d, hb'⟩ ≤ f a :=
      ih (show a ≤ ⟨a + d, hb'⟩ from Fin.le_iff_val_le_val.mpr (by simp)) (by simp) (by simp)
    have h2 := h ⟨a + d, hb'⟩ (by have := b.isLt; simp only; omega)
    have hb : b = ⟨a + d + 1, by have := b.isLt; omega⟩ := Fin.ext (by simp only; omega)
    rw [hb]
    exact h2.trans h1

theorem antitone_of_mem_dominant {m : Λc} (hm : m ∈ dominant E K p n) (w : Places) :
    Antitone (m.1.1 w) :=
  antitone_of_steps fun k hk => hm w k hk

theorem suffixSum_one (f : Fin n → ℤ) (hn : 0 < n) : suffixSum f 1 = f ⟨n - 1, by omega⟩ := by
  classical
  unfold suffixSum
  rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · intro b hb hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact absurd (Fin.ext (by have := b.isLt; simp only; omega)) hne
  · intro h
    exact absurd (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega) h

/-- Only finitely many dominant cocharacters lie below a given one. -/
theorem finite_dominant_le (μ : Λc) :
    {l | l ∈ dominant E K p n ∧ dominanceLe E K p n l μ}.Finite := by
  classical
  let lo : Places → Fin n → ℤ := fun w i => μ.1.1 w ⟨n - 1, by have := i.isLt; omega⟩
  let hi : Places → Fin n → ℤ := fun w i => (∑ i', μ.1.1 w i') - ((n : ℤ) - 1) * lo w i
  have hbox : ∀ l ∈ {l | l ∈ dominant E K p n ∧ dominanceLe E K p n l μ},
      l.1.1 ∈ Set.univ.pi (fun w => Set.univ.pi (fun i => Set.Icc (lo w i) (hi w i))) := by
    rintro l ⟨hdom, hle⟩
    have hlo : ∀ w (i : Fin n), lo w i ≤ l.1.1 w i := by
      intro w i
      have hn : 0 < n := by have := i.isLt; omega
      have h1 := hle.1 w 1 (by omega)
      rw [suffixSum_one _ hn, suffixSum_one _ hn] at h1
      exact h1.trans (antitone_of_mem_dominant hdom w (Fin.le_iff_val_le_val.mpr
        (by simp only; have := i.isLt; omega)))
    refine Set.mem_univ_pi.mpr fun w => Set.mem_univ_pi.mpr fun i => ⟨hlo w i, ?_⟩
    have htot := hle.2.1 w
    have hrest : ((n : ℤ) - 1) * lo w i ≤ ∑ i' ∈ Finset.univ.erase i, l.1.1 w i' := by
      have hcard : ((Finset.univ.erase i).card : ℤ) = (n : ℤ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have := i.isLt
        omega
      rw [← hcard, ← nsmul_eq_mul]
      apply Finset.card_nsmul_le_sum
      intro i' _
      have hlo' := hlo w i'
      simpa [lo] using hlo'
    have hsplit := Finset.add_sum_erase Finset.univ (l.1.1 w) (Finset.mem_univ i)
    show l.1.1 w i ≤ (∑ i', μ.1.1 w i') - ((n : ℤ) - 1) * lo w i
    linarith
  have hinj : Set.InjOn (fun l : Λc => l.1.1)
      {l | l ∈ dominant E K p n ∧ dominanceLe E K p n l μ} := by
    intro a ha b hb hab
    apply Subtype.ext
    exact Prod.ext hab (ha.2.2.2.trans hb.2.2.2.symm)
  exact Set.Finite.of_finite_image ((Set.Finite.pi fun w => Set.Finite.pi fun i =>
    Set.finite_Icc (lo w i) (hi w i)).subset (by
    rintro x ⟨l, hl, rfl⟩
    exact hbox l hl)) hinj

end Finite

section Triangular

variable (c : UnramifiedChart σ p n) (hp : IsUnramifiedAt p K)

/-- The diagonal entries of a point of `T ∩ K_p` are units. -/
theorem val_diag_of_torus_mem_level (u : c.torus) (hu : (u : LocalPoints σ p) ∈ c.level)
    (w : Places) (i : Fin n) :
    Valued.v ((pointUnit c.charts (u : LocalPoints σ p) : ChartMatrices) w i i) = 1 := by
  obtain ⟨hint, hinv⟩ := (c.mem_level _).mp hu
  set x := pointUnit c.charts (u : LocalPoints σ p)
  have hdiag := (c.mem_torus_iff _).mp u.2 w
  have hprod : ((x⁻¹ : ChartMatricesˣ) : ChartMatrices) w i i * (x : ChartMatrices) w i i = 1 := by
    have h := congrFun x.inv_mul w
    have h' := congrArg (fun M : Matrix (Fin n) (Fin n) (w.1.adicCompletion K) => M i i) h
    simp only [Pi.mul_apply, Pi.one_apply, Matrix.mul_apply, Matrix.one_apply_eq] at h'
    rw [Finset.sum_eq_single i] at h'
    · exact h'
    · intro b _ hb
      rw [hdiag hb, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h1 := hint w i i
  have h2 := hinv w i i
  rw [mem_adicCompletionIntegers] at h1 h2
  have h3 := congrArg Valued.v hprod
  rw [map_mul, map_one] at h3
  refine le_antisymm h1 ?_
  calc (1 : ℤᵐ⁰) = _ := h3.symm
    _ ≤ 1 * Valued.v ((x : ChartMatrices) w i i) := mul_le_mul_left h2 _
    _ = _ := one_mul _

/-- The diagonal entries of a point of the torus have the valuations of its cocharacter. -/
theorem val_diag_torus (t : c.torus) (w : Places) (i : Fin n) :
    Valued.v ((pointUnit c.charts (t : LocalPoints σ p) : ChartMatrices) w i i) =
      WithZero.exp (-(torusValAux c hp t).1.1 w i) := by
  obtain ⟨u, hu, ht⟩ := torusValAux_spec c hp t
  have hcoord : (pointUnit c.charts (t : LocalPoints σ p) : ChartMatrices) w i i =
      ((primeUnit p w ^ (torusValAux c hp t).1.1 w i : (w.1.adicCompletion K)ˣ) :
        w.1.adicCompletion K) * (pointUnit c.charts (u : LocalPoints σ p) : ChartMatrices) w i i := by
    have e : (t : LocalPoints σ p) =
        (c.cocharPoint (torusValAux c hp t) : LocalPoints σ p) * (u : LocalPoints σ p) :=
      congrArg Subtype.val ht
    rw [e, map_mul, Units.val_mul, Pi.mul_apply, c.pointUnit_cocharPoint, cocharMatrixUnit_val,
      Matrix.diagonal_mul]
  rw [hcoord, map_mul, valued_primeUnit_zpow w (hp w), val_diag_of_torus_mem_level c u hu,
    mul_one]

/-- The diagonal entries of a point of the Borel subgroup have the valuations of its torus
part. -/
theorem val_diag_borel (b : c.borel) (w : Places) (i : Fin n) :
    Valued.v ((pointUnit c.charts (b : LocalPoints σ p) : ChartMatrices) w i i) =
      WithZero.exp (-(torusValAux c hp (c.torusProjection b)).1.1 w i) := by
  rw [← val_diag_torus c hp (c.torusProjection b) w i]
  congr 1
  change _ = (pointUnit c.charts (c.torusPart b).1 : ChartMatrices) w i i
  rw [c.pointUnit_torusPart, diagPart_apply, ite_eq_left rfl]

/-- Principal-minor bounds on the Iwasawa valuation of `k μ(p)` for `k` in the level.
At each place, the full sum is preserved, and a lower bound for all sums of `j` coordinates
of `μ` bounds every sum of `j` coordinates of the resulting valuation. -/
theorem chartValuation_subsets (hn : 0 < n) (μ : Λc)
    {k : LocalPoints σ p} (hk : k ∈ c.level) :
    let l := chartValuation c hp hn (k * (c.cocharPoint μ : LocalPoints σ p))
    (∀ w, ∑ i, μ.1.1 w i = ∑ i, l.1.1 w i) ∧ l.1.2 = μ.1.2 ∧
      ∀ w (I : Finset (Fin n)) (b : ℤ),
        (∀ J : Finset (Fin n), J.card = I.card → b ≤ ∑ j ∈ J, μ.1.1 w j) →
        b ≤ ∑ i ∈ I, l.1.1 w i := by
  set g := k * (c.cocharPoint μ : LocalPoints σ p) with hg
  obtain ⟨hk₀, hb⟩ := (exists_mul_mem_borel c g).choose_spec
  set k₀ := (exists_mul_mem_borel c g).choose
  have hval : chartValuation c hp hn g = torusValAux c hp (c.torusProjection ⟨g * k₀, hb⟩) := by
    rw [chartValuation_apply, chartVal_eq c hp hn hk₀ hb]
    rfl
  rw [hval]
  set l := torusValAux c hp (c.torusProjection ⟨g * k₀, hb⟩)
  obtain ⟨hkint, hkinv⟩ := (c.mem_level _).mp hk
  obtain ⟨hk₀int, hk₀inv⟩ := (c.mem_level _).mp hk₀
  have hint : ∀ {x : ChartMatrices}, x ∈ integralMatrices K p n →
      ∀ w (i j : Fin n), Valued.v (x w i j) ≤ 1 := by
    intro x hx w i j
    have h := hx w i j
    rwa [mem_adicCompletionIntegers] at h
  let d : ∀ w : Places, Fin n → w.1.adicCompletion K := fun w i =>
    ((primeUnit p w ^ μ.1.1 w i : (w.1.adicCompletion K)ˣ) : w.1.adicCompletion K)
  have hcoords : ∀ w, (pointUnit c.charts (g * k₀) : ChartMatrices) w =
      (pointUnit c.charts k : ChartMatrices) w * Matrix.diagonal (d w) *
        (pointUnit c.charts k₀ : ChartMatrices) w := by
    intro w
    rw [hg, map_mul, map_mul, Units.val_mul, Units.val_mul, Pi.mul_apply, Pi.mul_apply,
      c.pointUnit_cocharPoint, cocharMatrixUnit_val]
  have hup : ∀ w, ((pointUnit c.charts (g * k₀) : ChartMatrices) w).BlockTriangular id := hb
  have hd : ∀ w (i : Fin n), Valued.v (d w i) = WithZero.exp (-μ.1.1 w i) :=
    fun w i => valued_primeUnit_zpow w (hp w) _
  have hdiagl : ∀ w (i : Fin n), Valued.v (((pointUnit c.charts k : ChartMatrices) w *
      Matrix.diagonal (d w) * (pointUnit c.charts k₀ : ChartMatrices) w) i i) =
        WithZero.exp (-l.1.1 w i) := by
    intro w i
    rw [← hcoords w]
    exact val_diag_borel c hp ⟨g * k₀, hb⟩ w i
  have htot : ∀ w, ∑ i, μ.1.1 w i = ∑ i, l.1.1 w i := by
    intro w
    refine sum_eq_of_triangular Valued.v (hint hkint w) (hint hkinv w)
      (congrFun (pointUnit c.charts k).mul_inv w) (hint hk₀int w) (hint hk₀inv w)
      (congrFun (pointUnit c.charts k₀).mul_inv w) (hd w) ?_ (hdiagl w)
    rw [← hcoords w]
    exact hup w
  have hmult : l.1.2 = μ.1.2 := by
    obtain ⟨w⟩ : Nonempty (FinitePlacesAbove K p) := inferInstance
    have key : ∀ m : Λc, (n : ℤ) * m.1.2 =
        ∑ i, m.1.1 w i + ∑ i, m.1.1 (placeConj (E := E) p w) i := by
      intro m
      have h := fun i : Fin n => (mem_localCocharacters _).mp m.2 w i
      rw [← Equiv.sum_comp Fin.revPerm (m.1.1 (placeConj (E := E) p w)),
        ← Finset.sum_add_distrib]
      simp only [Fin.revPerm_apply, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have h1 := key l
    have h2 := key μ
    rw [← htot w, ← htot (placeConj (E := E) p w)] at h1
    have h3 : (n : ℤ) * l.1.2 = n * μ.1.2 := by rw [h1, h2]
    exact mul_left_cancel₀ (by exact_mod_cast hn.ne') h3
  refine ⟨htot, hmult, ?_⟩
  intro w I b hb
  let e := I.orderEmbOfFin (rfl : I.card = I.card)
  have he : Finset.univ.map e.toEmbedding = I := Finset.map_orderEmbOfFin_univ _ _
  rw [← he, Finset.sum_map]
  refine sum_emb_ge_of_triangular Valued.v (hint hkint w) (hint hk₀int w)
    (hd w) ?_ (hdiagl w) e b ?_
  · rw [← hcoords w]
    exact hup w
  · intro f
    rw [← Finset.sum_map]
    exact hb _ (by simp)

/-- **Triangularity.** For dominant `μ` and `k` in the level, the Iwasawa valuation of
`k μ(p)` lies below `μ` in the dominance order. -/
theorem chartValuation_dominanceLe (hn : 0 < n) {μ : Λc} (hμ : μ ∈ dominant E K p n)
    {k : LocalPoints σ p} (hk : k ∈ c.level) :
    dominanceLe E K p n (chartValuation c hp hn (k * (c.cocharPoint μ : LocalPoints σ p))) μ := by
  obtain ⟨htot, hmult, hsub⟩ := chartValuation_subsets c hp hn μ hk
  refine ⟨?_, fun w => (htot w).symm, hmult⟩
  intro w j hj
  unfold suffixSum
  apply hsub
  intro J hJ
  have hc : J.card = j := by
    rw [← map_lastEmb j hj] at hJ
    simpa using hJ
  have h := suffixSum_le_sum_emb (antitone_of_mem_dominant hμ w)
    (J.orderEmbOfFin hc).toEmbedding
  rwa [← Finset.sum_map, Finset.map_orderEmbOfFin_univ] at h

end Triangular

end Langlands.Shimura.KottwitzUnramified.Satake
