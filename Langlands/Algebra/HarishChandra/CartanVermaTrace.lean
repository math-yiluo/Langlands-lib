import Langlands.Algebra.HarishChandra.CartanVermaModule
import Langlands.LinearAlgebra.HahnGradedTrace
import Mathlib.Algebra.Order.Floor.Semiring

/-! # The graded trace on a Cartan Verma module -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace Langlands.Algebra.HarishChandra

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private theorem repr_apply_of_diagonal {I V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis I ℂ V) (D : Module.End ℂ V) (c : I → ℂ)
    (hD : ∀ i, D (b i) = c i • b i) (v : V) (i : I) :
    b.repr (D v) i = c i * b.repr v i := by
  have h : (b.coord i).comp D = c i • b.coord i := by
    refine b.ext fun j => ?_
    change b.coord i (D (b j)) = c i • b.coord i (b j)
    rw [hD, map_smul]
    obtain rfl | hij := eq_or_ne j i
    · rfl
    · simp [Module.Basis.coord_apply, Finsupp.single_eq_of_ne' hij]
  exact LinearMap.congr_fun h v

namespace SortedWeightBasis

open Langlands.Algebra.UniversalEnveloping

variable {H : LieSubalgebra ℂ L} {X : H} (B : SortedWeightBasis H X)

/-- The degree of a Verma monomial is the negative real part of its root weight at `X`. -/
def highestWeightVermaDegree (e : B.NegativeExponents) : ℝ :=
  -(monomialRootWeight B.w e.1 X).re

theorem highestWeightVermaDegree_eq_sum (e : B.NegativeExponents) :
    B.highestWeightVermaDegree e = ∑ i, (e.1 i : ℝ) * (-realWeight B.w X i) := by
  simp only [highestWeightVermaDegree, realWeight_sum, mul_neg, Finset.sum_neg_distrib]

theorem highestWeightVermaDegree_finite (r : ℝ) :
    {e | B.highestWeightVermaDegree e ≤ r}.Finite := by
  classical
  let bound (i : Fin B.n) :=
    if realWeight B.w X i < 0 then ⌈r / (-realWeight B.w X i)⌉₊ else 0
  have hb (e : B.NegativeExponents) (he : B.highestWeightVermaDegree e ≤ r) (i : Fin B.n) :
      e.1 i ≤ bound i := by
    by_cases hi : realWeight B.w X i < 0
    · have hterm : (e.1 i : ℝ) * (-realWeight B.w X i) ≤ B.highestWeightVermaDegree e := by
        rw [highestWeightVermaDegree_eq_sum]
        refine Finset.single_le_sum (s := Finset.univ)
          (f := fun j : Fin B.n => (e.1 j : ℝ) * (-realWeight B.w X j))
          (fun j _ => ?_) (Finset.mem_univ i)
        by_cases hj : e.1 j = 0
        · simp [hj]
        · exact mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr (e.2 j hj).le)
      have hd := (le_div_iff₀ (neg_pos.mpr hi)).mpr (hterm.trans he)
      simpa only [bound, ite_eq_left hi, Nat.cast_le] using hd.trans (Nat.le_ceil _)
    · have hzero : e.1 i = 0 := by
        by_contra hn
        exact hi (e.2 i hn)
      simp [bound, hi, hzero]
  let encode (e : {e | B.highestWeightVermaDegree e ≤ r}) (i : Fin B.n) : Fin (bound i + 1) :=
    ⟨e.1.1 i, Nat.lt_succ_of_le (hb e.1 e.2 i)⟩
  have hinj : Function.Injective encode := by
    intro e f hef
    exact Subtype.ext (Subtype.ext (funext fun i => congrArg (fun g => (g i).1) hef))
  let _ := Finite.of_injective encode hinj
  exact Set.toFinite _

/-- The diagonal multiplier obtained by scaling each negative-root letter by `a i`. -/
def highestWeightVermaMultiplier (a : Fin B.n → ℂ) (e : B.NegativeExponents) : ℂ :=
  ∏ i, a i ^ e.1 i

variable (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ)

/-- The graded trace of the enveloping algebra action with the indicated diagonal twist. -/
def highestWeightVermaTrace (a : Fin B.n → ℂ) : U →ₗ[ℂ] HahnSeries ℝ ℂ :=
  (Langlands.Algebra.hahnGradedTrace B.highestWeightVermaDegree B.highestWeightVermaDegree_finite
    (B.highestWeightVermaBasis hab ν) (B.highestWeightVermaMultiplier a)).comp
    (highestWeightVermaAction H X ν).toLinearMap

private theorem highestWeightVermaDegree_shift (i : Fin B.n) (e f : B.NegativeExponents)
    (he : (B.highestWeightVermaBasis hab ν).repr
      (highestWeightVermaAction H X ν (ι (B.b i)) (B.highestWeightVermaBasis hab ν f)) e ≠ 0) :
    B.highestWeightVermaDegree e = B.highestWeightVermaDegree f + (-realWeight B.w X i) := by
  let b := B.highestWeightVermaBasis hab ν
  let ρ := highestWeightVermaAction H X ν
  let μ (g : B.NegativeExponents) := ν X + monomialRootWeight B.w g.1 X
  have hdiag (g : B.NegativeExponents) : ρ (ι (X : L)) (b g) = μ g • b g :=
    B.highestWeightVermaBasis_weight hab ν X g
  have hc := commutatorMap_ι (X : L) (B.b i)
  rw [commutatorMap_apply, B.lie_eq, map_smul] at hc
  have hc' : ι (X : L) * ι (B.b i) = ι (B.b i) * ι (X : L) + B.w i X • ι (B.b i) := by
    rw [← hc]
    abel
  have hv : ρ (ι (X : L)) (ρ (ι (B.b i)) (b f)) =
      ρ (ι (B.b i)) (ρ (ι (X : L)) (b f)) + B.w i X • ρ (ι (B.b i)) (b f) := by
    simpa only [map_mul, map_add, map_smul, Module.End.mul_apply,
      LinearMap.add_apply, LinearMap.smul_apply] using congrArg (fun z => ρ z (b f)) hc'
  have hh := congrArg (b.coord e) hv
  simp only [Module.Basis.coord_apply, repr_apply_of_diagonal b _ μ hdiag,
    hdiag f, map_add, map_smul, smul_eq_mul] at hh
  rw [← add_mul] at hh
  have hμ := mul_right_cancel₀ he hh
  have hre := congrArg Complex.re hμ
  change (ν X + monomialRootWeight B.w e.1 X).re =
    ((ν X + monomialRootWeight B.w f.1 X) + B.w i X).re at hre
  simp only [Complex.add_re] at hre
  dsimp [highestWeightVermaDegree, realWeight]
  linarith only [hre]

variable (a : Fin B.n → ℂ)
private theorem vermaIdeal_le_comap
    (twist : U →ₐ[ℂ] U)
    (hH : ∀ h : H, twist (ι (h : L)) = ι (h : L))
    (hF : ∀ i, twist (ι (B.b i)) = a i • ι (B.b i)) :
    vermaIdeal H X (-ν) ≤ (vermaIdeal H X (-ν)).comap twist.toLinearMap := by
  let J := vermaIdeal H X (-ν)
  have hpos : generatorRightIdeal (positiveRootSubmodule H X) ≤ J.comap twist.toLinearMap := by
    rw [positiveRootSubmodule_eq_span B.b B.w B.mem X, generatorRightIdeal_span_image,
      Submodule.span_le]
    rintro _ ⟨i, hi, v, rfl⟩
    change twist (ι (B.b i) * v) ∈ vermaIdeal H X (-ν)
    rw [map_mul, hF, smul_mul_assoc]
    apply Submodule.smul_mem
    apply positive_mul_mem_vermaIdeal
    rw [positiveRootSubmodule_eq_span B.b B.w B.mem X]
    exact Submodule.subset_span (Set.mem_image_of_mem B.b hi)
  have hcartan : cartanShiftSpan (-ν) ≤ J.comap twist.toLinearMap := by
    rw [cartanShiftSpan, Submodule.span_le]
    rintro _ ⟨h, v, rfl⟩
    change twist ((ι (h : L) - algebraMap ℂ U ((-ν) h)) * v) ∈ vermaIdeal H X (-ν)
    rw [map_mul, map_sub, hH, AlgHom.commutes]
    exact cartan_mul_mem_vermaIdeal X (-ν) h (twist v)
  exact sup_le hpos hcartan

private def vermaTwist
    (twist : U →ₐ[ℂ] U)
    (hH : ∀ h : H, twist (ι (h : L)) = ι (h : L))
    (hF : ∀ i, twist (ι (B.b i)) = a i • ι (B.b i)) :
    Module.End ℂ (U ⧸ vermaIdeal H X (-ν)) :=
  (vermaIdeal H X (-ν)).mapQ (vermaIdeal H X (-ν)) twist.toLinearMap
    (vermaIdeal_le_comap B ν a twist hH hF)

variable (twist : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ L)
variable (hH : ∀ h : H, twist (ι (h : L)) = ι (h : L))
variable (hF : ∀ i, twist (ι (B.b i)) = a i • ι (B.b i))

private theorem vermaTwist_mkQ (z : U) :
    vermaTwist B ν a twist hH hF ((vermaIdeal H X (-ν)).mkQ z) =
      (vermaIdeal H X (-ν)).mkQ (twist z) :=
  rfl

private theorem vermaTwist_basis (e : B.NegativeExponents) :
    vermaTwist B ν a twist hH hF (B.highestWeightVermaBasis hab ν e) =
      B.highestWeightVermaMultiplier a e • B.highestWeightVermaBasis hab ν e := by
  rw [highestWeightVermaBasis_apply, vermaTwist_mkQ, ← map_smul]
  apply congrArg (vermaIdeal H X (-ν)).mkQ
  rw [orderedPBWMonomial, map_list_prod, List.map_ofFn]
  have h : (twist ∘ fun i : Fin B.n => ι (B.b i) ^ e.1 i) =
      fun i => a i ^ e.1 i • (ι (B.b i) ^ e.1 i : U) := by
    funext i
    simp only [Function.comp_apply, map_pow, hF, smul_pow]
  rw [h]
  exact ofFn_prod_smul _ _

private theorem vermaTwist_action (i : Fin B.n) (v : U ⧸ vermaIdeal H X (-ν)) :
    vermaTwist B ν a twist hH hF (highestWeightVermaAction H X ν (ι (B.b i)) v) =
      a i • highestWeightVermaAction H X ν (ι (B.b i)) (vermaTwist B ν a twist hH hF v) := by
  obtain ⟨z, rfl⟩ := (vermaIdeal H X (-ν)).mkQ_surjective v
  rw [highestWeightVermaAction_ι_mk, vermaTwist_mkQ, vermaTwist_mkQ,
    highestWeightVermaAction_ι_mk, map_mul, map_neg, hF, ← smul_neg,
    mul_smul_comm, map_smul]

/-- Cycling a root letter through the graded trace shifts the degree by its negative real
weight and multiplies the coefficient by its eigenvalue for the twist. -/
theorem highestWeightVermaTrace_ι_mul (twist : U →ₐ[ℂ] U)
    (hH : ∀ h : H, twist (ι (h : L)) = ι (h : L))
    (hF : ∀ i, twist (ι (B.b i)) = a i • ι (B.b i))
    (i : Fin B.n) (z : U) :
    B.highestWeightVermaTrace hab ν a (ι (B.b i) * z) =
      HahnSeries.single (-realWeight B.w X i) (a i) *
        B.highestWeightVermaTrace hab ν a (z * ι (B.b i)) := by
  simp only [highestWeightVermaTrace, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  refine Langlands.Algebra.hahnGradedTrace_mul _ _ _ _ _ _ _ _ (fun e f he => ⟨?_, ?_⟩)
  · exact B.highestWeightVermaDegree_shift hab ν i e f he
  · let b := B.highestWeightVermaBasis hab ν
    let Q := vermaTwist B ν a twist hH hF
    let A := highestWeightVermaAction H X ν (ι (B.b i))
    let q := B.highestWeightVermaMultiplier a
    have hdiag (g : B.NegativeExponents) : Q (b g) = q g • b g :=
      B.vermaTwist_basis hab ν a twist hH hF g
    have hv : Q (A (b f)) = a i • A (Q (b f)) := B.vermaTwist_action ν a twist hH hF i (b f)
    have hh := congrArg (b.coord e) hv
    simp only [Module.Basis.coord_apply, repr_apply_of_diagonal b Q q hdiag, hdiag f,
      map_smul, smul_eq_mul] at hh
    exact mul_right_cancel₀ he (by simpa only [mul_assoc] using hh)

/-- The trace coefficients of a Cartan word are the weighted products of the Cartan
eigenvalues over the PBW monomials of the given degree. -/
theorem highestWeightVermaTrace_coeff_cartanWord (a : Fin B.n → ℂ) (w : List H) (r : ℝ) :
    (B.highestWeightVermaTrace hab ν a (w.map (fun h : H => ι (h : L))).prod).coeff r =
      ∑ e ∈ Langlands.Algebra.degreeFiber B.highestWeightVermaDegree
        B.highestWeightVermaDegree_finite r,
        B.highestWeightVermaMultiplier a e *
          (w.map fun h => ν h + monomialRootWeight B.w e.1 h).prod := by
  rw [highestWeightVermaTrace, LinearMap.comp_apply, Langlands.Algebra.hahnGradedTrace_coeff]
  refine Finset.sum_congr rfl fun e _ => ?_
  let b := B.highestWeightVermaBasis hab ν
  let ρ := highestWeightVermaAction H X ν
  have hw (w : List H) :
      ρ (w.map (fun h : H => ι (h : L))).prod (b e) =
        (w.map fun h => ν h + monomialRootWeight B.w e.1 h).prod • b e := by
    induction w with
    | nil => simp
    | cons h w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih, map_smul]
      rw [B.highestWeightVermaBasis_weight hab ν h e, List.map_cons, List.prod_cons, smul_smul,
        mul_comm]
  change B.highestWeightVermaMultiplier a e * b.repr (ρ _ (b e)) e = _
  rw [hw, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

end SortedWeightBasis

end Langlands.Algebra.HarishChandra
