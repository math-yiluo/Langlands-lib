import Langlands.Endoscopy.TransferFactor.ArchCentralCancellation
import Langlands.Global.PositiveRealTorusCurve
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # Two rational dilations per coordinate of a twisted split component -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral
open GroupScheme Global Global.AdelicGroupPoints Global.PositiveRealTorus
open Stabilization.TwistedElliptic

universe u v

private theorem irrational_log_two_div_log_three :
    Irrational (Real.log 2 / Real.log 3) := by
  rintro ⟨q, hq⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp : 0 < (q : ℝ) := hq.symm ▸ div_pos h2 h3
  have hn : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hp)
  rw [Rat.cast_def] at hq
  have he := (div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero) h3.ne').mp hq
  have he' : Real.log ((3 : ℝ) ^ q.num.natAbs) = Real.log ((2 : ℝ) ^ q.den) := by
    rw [Real.log_pow, Real.log_pow, Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast hn.le),
      he, mul_comm]
  have he'' : (3 : ℕ) ^ q.num.natAbs = 2 ^ q.den := by
    have hd := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity : 0 < (3 : ℝ) ^ q.num.natAbs))
      (Set.mem_Ioi.mpr (by positivity : 0 < (2 : ℝ) ^ q.den)) he'
    exact_mod_cast hd
  have hodd : Odd ((3 : ℕ) ^ q.num.natAbs) := (show Odd (3 : ℕ) by decide).pow
  rw [he''] at hodd
  exact Nat.not_odd_iff_even.mpr ((show Even (2 : ℕ) by decide).pow_of_ne_zero q.den_ne_zero) hodd

/-- A continuous one-parameter character whose values at both logarithms
are torsion vanishes in additive notation. -/
theorem trivial_of_two_primes (f : ℝ → ℂˣ) (hc : Continuous f) (hz : f 0 = 1)
    (hadd : ∀ t s, f (t + s) = f t * f s)
    (h2 : IsOfFinOrder (f (Real.log 2))) (h3 : IsOfFinOrder (f (Real.log 3))) :
    ∀ t, f t = 1 := by
  obtain ⟨n, hn, en⟩ := h2.exists_pow_eq_one
  obtain ⟨m, hm, em⟩ := h3.exists_pow_eq_one
  let B : AddSubgroup ℝ := {
    carrier := {t | f t ^ (n*m) = 1}
    zero_mem' := by simp [hz]
    add_mem' := by
      intro x y hx hy
      change f x ^ (n*m) = 1 at hx
      change f y ^ (n*m) = 1 at hy
      show f (x+y) ^ (n*m) = 1
      rw [hadd, mul_pow, hx, hy, one_mul]
    neg_mem' := by
      intro x hx
      change f x ^ (n*m) = 1 at hx
      have hi : f (-x) = (f x)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hadd, neg_add_cancel, hz])
      show f (-x) ^ (n*m) = 1
      rw [hi, inv_pow, hx, inv_one] }
  have hB : AddSubgroup.closure {Real.log 2, Real.log 3} ≤ B := by
    rw [AddSubgroup.closure_le, Set.pair_subset_iff]
    exact ⟨show f (Real.log 2) ^ (n*m) = 1 by rw [pow_mul, en, one_pow],
      show f (Real.log 3) ^ (n*m) = 1 by rw [Nat.mul_comm, pow_mul, em, one_pow]⟩
  have hall (t : ℝ) : f t ^ (n*m) = 1 :=
    closure_minimal (show (AddSubgroup.closure {Real.log 2, Real.log 3} : Set ℝ) ⊆ B from hB)
      (show IsClosed (B : Set ℝ) from isClosed_eq (hc.pow _) continuous_const)
      (dense_addSubgroupClosure_pair_iff.mpr irrational_log_two_div_log_three t)
  have hpow (t : ℝ) (k : ℕ) : f (k • t) = f t ^ k := by
    induction k with
    | zero => simp [hz]
    | succ k ih => rw [succ_nsmul, hadd, ih, pow_succ]
  intro t
  have hk : ((n*m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hn hm).ne'
  have h := hall (((n*m : ℕ) : ℝ)⁻¹ • t)
  rwa [← hpow, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hk] at h

namespace Dilation

variable {F : Type u} [Field F] [NumberField F]
  {I : Type u} [Fintype I] [DecidableEq I]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)

/-- Put a positive integer in one coordinate of the split torus over `F`. -/
def point (i : I) (n : ℕ) (hn : n ≠ 0) : RationalGroupPoints F T.toGrp :=
  (coordinates F I T e F).symm (Pi.mulSingle i (Units.mk0 (n : F) (Nat.cast_ne_zero.mpr hn)))

variable [IsAffine T.toGrp.X.left]

/-- The finite part of the principal point, with identity at infinity. -/
def finitePart (i : I) (n : ℕ) (hn : n ≠ 0) : AdelicGroupPoints F T.toGrp :=
  ofFinite F T.toGrp (finite F T.toGrp (rational F T.toGrp (point T e i n hn)))

open private Langlands.Global.PositiveRealTorus.coordinates_affinePointMap from
  Langlands.Global.PositiveRealTorusCurve

theorem point_split (i : I) (n : ℕ) (hn : n ≠ 0) :
    rational F T.toGrp (point T e i n hn) =
      (expCurve T e (Pi.single i 1) (Real.log n)).val * finitePart T e i n hn := by
  apply (AdelicGroupPoints.split F T.toGrp).injective
  rw [split_apply, split_apply, map_mul, map_mul, finitePart, infinite_ofFinite, finite_ofFinite,
    mul_one, expCurve, finite_full, one_mul, infinite_full]
  congr 1
  apply (coordinates F I T e (InfiniteAdeleRing F)).injective
  rw [MulEquiv.apply_symm_apply]
  funext j
  let q := point T e i n hn
  change coordinates F I T e _ (GroupScheme.affinePointMap T.toGrp
    (CommAlgCat.ofHom (AlgHom.fst F (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))
    (GroupScheme.affinePointMap T.toGrp (CommAlgCat.ofHom
      (Algebra.ofId F (AdeleRing (𝓞 F) F))) q)) j = _
  dsimp only [q]
  rw [Langlands.Global.PositiveRealTorus.coordinates_affinePointMap]
  have hc := Langlands.Global.PositiveRealTorus.coordinates_affinePointMap T e
    (Algebra.ofId F (AdeleRing (𝓞 F) F)) (point T e i n hn) j
  change coordinates F I T e (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)
    (rational F T.toGrp (point T e i n hn)) j = _ at hc
  rw [rational] at hc
  rw [hc, point, MulEquiv.apply_symm_apply]
  apply Units.ext
  change (AlgHom.fst F (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
    (Algebra.ofId F (AdeleRing (𝓞 F) F)
      ((Pi.mulSingle i (Units.mk0 (n : F) (Nat.cast_ne_zero.mpr hn)) : I → Fˣ) j).val) =
    PositiveRealIdeles.infiniteRealEmbedding F (Real.exp (Real.log n * (Pi.single i 1 : I → ℝ) j))
  by_cases h : j = i
  · subst j
    simp only [Pi.mulSingle_eq_same, Units.val_mk0, Pi.single_eq_same, mul_one,
      Real.exp_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), map_natCast]
  · simp only [Pi.mulSingle_eq_of_ne h, Units.val_one, Pi.single_eq_of_ne h, mul_zero,
      Real.exp_zero, map_one]

variable (χ : AdelicGroupPoints F T.toGrp →ₜ* ℂˣ)

/-- Only two finite components per coordinate enter the criterion. -/
def FiniteOrderAtPrimes : Prop :=
  ∀ i, IsOfFinOrder (χ (finitePart T e i 2 (by decide))) ∧
    IsOfFinOrder (χ (finitePart T e i 3 (by decide)))

theorem finitePart_eq (hχ : ∀ q, χ (rational F T.toGrp q) = 1)
    (i : I) (n : ℕ) (hn : n ≠ 0) :
    χ (finitePart T e i n hn) = (χ (expCurve T e (Pi.single i 1) (Real.log n)).val)⁻¹ := by
  have h := hχ (point T e i n hn)
  rw [point_split, map_mul] at h
  exact eq_inv_of_mul_eq_one_right h

theorem trivial_iff (hχ : ∀ q, χ (rational F T.toGrp q) = 1) :
    (∀ x : intrinsicSubgroup F T, χ x.val = 1) ↔ FiniteOrderAtPrimes T e χ := by
  constructor
  · intro h i
    simp only [finitePart_eq T e χ hχ, h, inv_one, IsOfFinOrder.one, and_self]
  · intro h x
    have ht (i : I) (t : ℝ) : χ (expCurve T e (Pi.single i 1) t).val = 1 := by
      obtain ⟨h2,h3⟩ := h i
      rw [finitePart_eq T e χ hχ, isOfFinOrder_inv_iff, Nat.cast_ofNat] at h2 h3
      apply trivial_of_two_primes (fun u => χ (expCurve T e (Pi.single i 1) u).val)
        (χ.continuous.comp (continuous_subtype_val.comp (continuous_expCurve T e _))) _ _ h2 h3 t
      · rw [expCurve_zero, Subgroup.coe_one, map_one]
      · intro r s
        rw [expCurve_add, Subgroup.coe_mul, map_mul]
    have hi (i : I) (s : ℝ≥0ˣ) : χ (full F I T e (Pi.mulSingle i s)) = 1 := by
      have he : (expCurve T e (Pi.single i 1) (Real.log (s.val : ℝ))).val =
          full F I T e (Pi.mulSingle i s) := by
        change full F I T e (fun j => expUnit (Real.log (s.val : ℝ) * (Pi.single i 1 : I → ℝ) j)) = _
        apply congrArg (full F I T e)
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · rw [Pi.single_eq_of_ne hj, mul_zero, Pi.mulSingle_eq_of_ne hj]
          exact Units.ext (NNReal.eq Real.exp_zero)
      rw [← he, ht]
    have hx := (subgroup_eq_intrinsicSubgroup F I T e).ge x.property
    obtain ⟨s, hs⟩ := hx
    let ψ := χ.toMonoidHom.comp (full F I T e)
    rw [← hs]
    change ψ s = 1
    rw [← Finset.univ_prod_mulSingle s, map_prod]
    exact Finset.prod_eq_one fun i _ => hi i (s i)

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {j : T.toGrp ⟶ G}

/-- The positive part of the embedding of a twisted split component. -/
def intoCentre (hj : IsTwistedSplitComponent θ j) (x : intrinsicSubgroup F T) :
    positiveTwistedCentre θ :=
  ⟨pointMap F T.toGrp G (Adeles F) j x.val, hj.imageSubgroup_le ⟨x.val, x.property, rfl⟩⟩

/-- The prime test for an archimedean product identified with the positive restriction
of a continuous adelic torus character trivial on principal points. -/
theorem cancel_iff (hG : IsConnectedReductive G) (hj : IsTwistedSplitComponent θ j)
    {J : Type v} [Fintype J] (a : J → positiveTwistedCentre θ →* ℂˣ)
    (hχ : ∀ q, χ (rational F T.toGrp q) = 1)
    (he : ∀ x : intrinsicSubgroup F T, χ x.val = ∏ k, a k (intoCentre T hj x)) :
    multiplier a = 1 ↔ FiniteOrderAtPrimes T e χ := by
  rw [← trivial_iff T e χ hχ]
  have eq (x : intrinsicSubgroup F T) : χ x.val = multiplier a (intoCentre T hj x) := he x
  constructor
  · intro h x
    rw [eq, h, MonoidHom.one_apply]
  · intro h
    apply MonoidHom.ext
    intro z
    have hz := (positiveTwistedCentre_eq_imageSubgroup hG hj).le z.property
    obtain ⟨x, hx, hzx⟩ := hz
    have h' : intoCentre T hj ⟨x,hx⟩ = z := Subtype.ext hzx
    rw [← h', ← eq, h, MonoidHom.one_apply]

end Dilation
end Langlands.Endoscopy.TransferFactor.ArchCentral
