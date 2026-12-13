import Langlands.Covering.KazhdanPatterson.KPRankTwoComplexPlaceJacquet
import Langlands.Covering.KazhdanPatterson.KPRankTwoFiniteWhittakerLine
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalWeight
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceFlatRestriction
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerResidueStatement

/-! # The complex inducing weights on the rank-two root line -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NumberField KTheory Langlands.Archimedean
open Langlands.Covering.GenuineAutomorphic KPRankTwoGaussExpansion
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open scoped Classical

attribute [local instance] trivialCoefficientAction

/-- The factor on the rank-two root line is the normalized absolute value of
 the ratio of the two diagonal entries raised to half the root parameter. -/
theorem principalSeriesCharacter_kpRankTwoRootDirection
    (k : Fin 2 → ℤ) (s : Fin 2 → ℂ) (d : Fin 2 → ℂˣ) (z : ℂ) :
    principalSeriesCharacter ℂ 2 (kpComplexCharacterFamily k (s + z • kpRankTwoRootDirection)) d =
      principalSeriesCharacter ℂ 2 (kpComplexCharacterFamily k s) d *
        ((‖(d 0 : ℂ) / (d 1 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (z / 2) := by
  have h (i : Fin 2) : 0 < ‖(d i : ℂ)‖ ^ 2 := pow_pos (norm_pos_iff.mpr (d i).ne_zero) _
  have he (a : ℝ) (ha : 0 < a) (b : ℂ) :
      (a : ℂ) ^ b = Complex.exp (Real.log a * b) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'), ← Complex.ofReal_log ha.le]
  have hratio : ((‖(d 0 : ℂ) / (d 1 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (z / 2) =
      ((‖(d 0 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (z * (1 / 2)) *
      ((‖(d 1 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (z * -(1 / 2)) := by
    rw [norm_div, div_pow, he _ (div_pos (h 0) (h 1)), he _ (h 0), he _ (h 1),
      Real.log_div (h 0).ne' (h 1).ne', Complex.ofReal_sub, ← Complex.exp_add]
    congr 1
    ring
  rw [hratio]
  have hχ (i : Fin 2) :
      kpComplexCharacterFamily k (s + z • kpRankTwoRootDirection) i (d i) =
        kpComplexCharacterFamily k s i (d i) *
          ((‖(d i : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (z * kpRankTwoRootDirection i) := by
    simp only [kpComplexCharacterFamily, dite_eq_left i.isLt, kpComplexCharacter,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.cpow_add _ _ (by exact_mod_cast (h i).ne' :
        ((‖(d i : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0), mul_assoc]
  simp only [principalSeriesCharacter, Fin.prod_univ_two, hχ,
    show kpRankTwoRootDirection 0 = 1 / 2 from rfl, show kpRankTwoRootDirection 1 = -(1 / 2) from rfl]
  ring

/-- The normalized principal-series character never vanishes on a complex diagonal. -/
theorem principalSeriesCharacter_kpComplex_ne_zero {r : ℕ} (k : Fin r → ℤ)
    (s : Fin r → ℂ) (d : Fin r → ℂˣ) :
    principalSeriesCharacter ℂ r (kpComplexCharacterFamily k s) d ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have h := norm_ne_zero_iff.mpr (d i).ne_zero
  have ha (m : ℕ) : ((‖(d i : ℂ)‖ ^ m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero m h
  simp only [kpComplexCharacterFamily, dite_eq_left i.isLt, kpComplexCharacter]
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (div_ne_zero (d i).ne_zero
    (Complex.ofReal_ne_zero.mpr h))) (Complex.cpow_ne_zero_iff.mpr (Or.inl (ha _))))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (ha _)))

theorem differentiable_principalSeriesCharacter_kpRankTwoRootDirection
    (k : Fin 2 → ℤ) (s : Fin 2 → ℂ) (d : Fin 2 → ℂˣ) :
    Differentiable ℂ (fun z : ℂ => principalSeriesCharacter ℂ 2
      (kpComplexCharacterFamily k (s + z • kpRankTwoRootDirection)) d) := by
  have hn : ((‖(d 0 : ℂ) / (d 1 : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (div_ne_zero (d 0).ne_zero (d 1).ne_zero))
  simp_rw [principalSeriesCharacter_kpRankTwoRootDirection, Complex.cpow_def_of_ne_zero hn]
  fun_prop

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))

local notation "E[" p "]" => kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex p) 2
local notation "pr[" p "]" => projection (D.localCocycle (Sum.inr p))

omit [NeZero n] in
theorem kpRankTwoLocalRootAbs_inr_eq (p : InfinitePlace K)
    (x : (D.localCocycle (.inr p)).Extension) (d : Fin 2 → ℂˣ)
    (hx : E[p] (pr[p] x) = diagonalUnits d) :
    kpRankTwoLocalRootAbs D (.inr p) x = ‖(d 0 : ℂ) / (d 1 : ℂ)‖ ^ 2 := by
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)
  have hd (i : Fin 2) : e ((pr[p] x).val i i) = (d i : ℂ) := by
    have he := congrArg (fun g : Langlands.GeneralLinear 2 ℂ => g.val i i) hx
    change e ((pr[p] x).val i i) = Matrix.diagonal (fun l => (d l : ℂ)) i i at he
    rw [Matrix.diagonal_apply_eq] at he
    exact he
  have hiso : Isometry e :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)).isometry
  change ‖(show p.Completion from (pr[p] x).val 0 0 / (pr[p] x).val 1 1)‖ ^ p.mult = _
  rw [(IsTotallyComplex.isComplex p).mult_eq_two, ← hiso.norm_map_of_map_zero (map_zero e),
    map_div₀, hd, hd]

variable (S : Finset (Langlands.Global.FinitePlace K))
  (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)
  (j : KPComplexPlaceLiftFamily D)
  (hsec : ∀ p g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex p) 2
    (projection (D.localCocycle (.inr p)) (j p g)) = g)
  (hproj : ∀ p g, kpNumberFieldAdelicProjection D (D.localEmbedding (.inr p) (j p g)) =
    (Langlands.Global.ArchimedeanPlaceModel.ofIsComplex (IsTotallyComplex.isComplex p)).inclusion 2 g)

local notation "weight[" p "]" => kpRankTwoWhittakerLocalWeight D S hB ωStar (Sum.inr p)
local notation "s[" p "]" => MonoidHom.comp (D.localEmbedding (Sum.inr p)) (j p)
local notation "δ[" p "]" => kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex p)
  (s[p]) (hproj p)

include hsec in
/-- The complex weight in the finite Whittaker expression agrees with the genuine
principal-series weight on the root line. -/
theorem kpRankTwoWhittakerLocalWeight_inr_mul_rootAbs
    (ε : rootsOfUnity n K →* ℂˣ)
    (hε : ∀ (a : rootsOfUnity n K) (ha : inl D.cocycle a ∈ kpRankTwoWhittakerAdelicTorus D S),
      ωStar ⟨_, ha⟩ = ε a)
    (ω : kpPowerCenterPreimage D 0 →* ℂˣ)
    (hle : kpPowerCenterPreimage D 0 ≤ kpRankTwoWhittakerAdelicTorus D S)
    (hω : ∀ m : kpPowerCenterPreimage D 0, ωStar ⟨m, hle m.2⟩ = ω m)
    (p : InfinitePlace K) (k : Fin 2 → ℤ) (e : Fin 2 → ℂ)
    (hdiag : ∀ d : Fin 2 → ℂˣ, (ω (δ[p] d) : ℂ) = ∏ i, kpComplexCharacter (k i) (e i) (d i))
    (a : rootsOfUnity n K) (d : Fin 2 → ℂˣ) (z : ℂ) :
    let x := inl (D.localCocycle (.inr p)) a * j p (diagonalUnits d)
    weight[p] x * ((kpRankTwoLocalRootAbs D (.inr p) x : ℂ) ^ (z / 2)) =
      (ε a : ℂ) * principalSeriesCharacter ℂ 2
        (kpComplexCharacterFamily k (e + z • kpRankTwoRootDirection)) d := by
  intro x
  have hx : E[p] (pr[p] x) = diagonalUnits d := by
    simp only [x, map_mul, projection_inl, one_mul, hsec]
  have ht (m : kpPowerCenterPreimage D 0) : ωStar ⟨m, hle m.2⟩ = kpEisensteinTwist D 0 0 ω m := by
    rw [hω]
    apply Units.ext
    simp [kpEisensteinTwist_apply, borelHeightCharacter]
  rw [kpRankTwoLocalRootAbs_inr_eq D p x d hx, principalSeriesCharacter_kpRankTwoRootDirection]
  dsimp only [x]
  have hg : j p (diagonalUnits d) ∈ kpRankTwoWhittakerLocalTorus D S (.inr p) := by
    let f := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)
    let d' : Fin 2 → p.Completionˣ := fun i => Units.map f.symm.toMonoidHom (d i)
    refine (mem_localTorus_iff D S _ _).mpr ⟨d', mem_coordinates_inr S p d', ?_⟩
    apply E[p].injective
    rw [hsec]
    apply Units.ext
    ext i l
    change Matrix.diagonal (fun k => (d k : ℂ)) i l =
      f (Matrix.diagonal (fun k => (d' k : p.Completion)) i l)
    by_cases hil : i = l
    · subst l
      simp [d']
    · rw [Matrix.diagonal_apply_ne _ hil, Matrix.diagonal_apply_ne _ hil, map_zero]
  have he := kpComplexPlaceDiagonalTwistedWeight D 0 (IsTotallyComplex.isComplex p)
    ω (s[p]) (hproj p) k e 0 hdiag d
  rw [add_zero, ← ht] at he
  rw [weight_inl_mul D S hB ωStar ε hε, weight_of_mem' D S hB ωStar hg, ← he, mul_assoc]
  rfl

end Langlands.KazhdanPatterson
