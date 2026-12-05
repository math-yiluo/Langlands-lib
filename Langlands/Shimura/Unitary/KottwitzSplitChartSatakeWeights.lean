import Langlands.Shimura.Unitary.KottwitzSplitChartMeasureNormalization
import Langlands.Shimura.Unitary.KottwitzMinusculeSupport
import Langlands.Shimura.Unitary.KottwitzSphericalBaseChange
import Langlands.Shimura.Unitary.KottwitzHarrisComparison
import Langlands.BaseChange.SphericalSeparation
import Langlands.Shimura.Unitary.KottwitzSatakeCoefficients

/-!
# Spherical sections of a split chart on Iwasawa representatives

At an unramified chart of size `r + 1` above a prime `p` at which every place of `E` splits in
`K`, the group `G(ℚ_p)` is `Π_{w upper} GL_{r+1}(K_w) × GL_1(ℚ_p)` (`baseCoordinates`). This
module evaluates the product `splitBaseSection` of the normalized spherical sections of these
factors (`sphericalPrincipalSeriesSection`, parameters `z_w` and `z₁`) on the Iwasawa
representatives `t u` of the cosets of the hyperspecial level, and integrates spherical Hecke
functions against it.

## Main results

* `sphericalSectionWeight`: the value `√q^{-ρ(ν)} Π_k z_k^{ν_k}` of a normalized spherical
  section on an upper triangular matrix with diagonal orders `ν`, and its additivity in `ν`.
* `labelledExponent_normCochar`: the labelled exponents of the norm of a cocharacter are sums
  along the Frobenius orbit of the label.
* `SphericalBaseChange.mapDomain_baseExponent`: a spherical base change datum pushes the
  coefficients of `B.hom f` along the base exponents to those of `f` along the norms of the
  extension exponents.
* `baseCoordinates_iwasawa_fst`, `baseCoordinates_iwasawa_snd`: the coordinates of `t u`.
* `splitBaseSection_out`: the product section at a coset representative is the weight
  `splitBaseWeight` of the coset's Iwasawa exponent.
* `integral_complexHeckeFunction_splitBaseSection`, `integral_fj_splitBaseSection`: the
  integrals of a spherical Hecke function, and of the base change `f_j` of `φ_j`, against the
  product section.
-/

noncomputable section

open NumberField IsDedekindDomain Topology MeasureTheory
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.TraceFormula Langlands.Unramified Langlands.Correspondence

section SectionWeight

variable {r : ℕ}

theorem regularElementaryRho_add (ν ν' : Fin (r + 1) → ℤ) :
    regularElementaryRho (ν + ν') = regularElementaryRho ν + regularElementaryRho ν' := by
  simp only [regularElementaryRho, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem regularElementaryRho_zero : regularElementaryRho (0 : Fin (r + 1) → ℤ) = 0 := by
  simp [regularElementaryRho]

theorem regularElementaryRho_sum {ι : Type*} (s : Finset ι) (ν : ι → Fin (r + 1) → ℤ) :
    regularElementaryRho (∑ i ∈ s, ν i) = ∑ i ∈ s, regularElementaryRho (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [regularElementaryRho_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, regularElementaryRho_add, ih,
      Finset.sum_insert ha]

theorem regularElementaryRho_nsmul (d : ℕ) (ν : Fin (r + 1) → ℤ) :
    regularElementaryRho (d • ν) = d * regularElementaryRho ν := by
  simp only [regularElementaryRho, Pi.smul_apply, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The value of a normalized spherical section of `GL_{r+1}` on an upper triangular matrix with
diagonal orders `ν`, for residue cardinality `q` and parameter `z`
(`sphericalPrincipalSeriesSection_of_isUpperTriangular`). -/
def sphericalSectionWeight (q : ℕ) (z : Fin (r + 1) → ℂˣ) (ν : Fin (r + 1) → ℤ) : ℂ :=
  ((Real.sqrt (q : ℝ) : ℝ) : ℂ) ^ (-regularElementaryRho ν) * ∏ k, (z k : ℂ) ^ ν k

theorem sqrt_natCast_ne_zero {q : ℕ} (hq : 0 < q) : ((Real.sqrt (q : ℝ) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hq))

theorem sphericalSectionWeight_add {q : ℕ} (hq : 0 < q) (z : Fin (r + 1) → ℂˣ)
    (ν ν' : Fin (r + 1) → ℤ) :
    sphericalSectionWeight q z (ν + ν') =
      sphericalSectionWeight q z ν * sphericalSectionWeight q z ν' := by
  unfold sphericalSectionWeight
  rw [regularElementaryRho_add, neg_add, zpow_add₀ (sqrt_natCast_ne_zero hq)]
  simp only [Pi.add_apply, zpow_add₀ (Units.ne_zero _), Finset.prod_mul_distrib]
  ring

theorem sphericalSectionWeight_zero (q : ℕ) (z : Fin (r + 1) → ℂˣ) :
    sphericalSectionWeight q z 0 = 1 := by
  simp [sphericalSectionWeight, regularElementaryRho_zero]

theorem sphericalSectionWeight_sum {q : ℕ} (hq : 0 < q) (z : Fin (r + 1) → ℂˣ) {ι : Type*}
    (s : Finset ι) (ν : ι → Fin (r + 1) → ℤ) :
    sphericalSectionWeight q z (∑ i ∈ s, ν i) = ∏ i ∈ s, sphericalSectionWeight q z (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sphericalSectionWeight_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, sphericalSectionWeight_add hq, ih, Finset.prod_insert ha]

theorem sqrt_natCast_pow (q d : ℕ) :
    Real.sqrt ((q ^ d : ℕ) : ℝ) = Real.sqrt (q : ℝ) ^ d := by
  rw [Nat.cast_pow, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
    Real.mul_self_sqrt (Nat.cast_nonneg q)]

theorem sphericalSectionWeight_nsmul (q d : ℕ) (z : Fin (r + 1) → ℂˣ) (ν : Fin (r + 1) → ℤ) :
    sphericalSectionWeight q z (d • ν) = sphericalSectionWeight (q ^ d) (fun k => z k ^ d) ν := by
  unfold sphericalSectionWeight
  rw [regularElementaryRho_nsmul, sqrt_natCast_pow, Complex.ofReal_pow, ← zpow_natCast,
    ← zpow_mul]
  congr 1
  · congr 1
    ring
  · refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, nsmul_eq_mul]
    rw [Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]

end SectionWeight

section Exponents

variable {S : Type*} [Fintype S] {n : ℕ}

theorem cocharExtend_add (a a' : ℤ × (S → Fin n → ℤ)) (x : S × Bool) (k : Fin n) :
    cocharExtend (a + a') x k = cocharExtend a x k + cocharExtend a' x k := by
  unfold cocharExtend
  split_ifs
  · simp only [Prod.snd_add, Pi.add_apply]
  · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring

theorem cocharExtend_sum {ι : Type*} (s : Finset ι) (a : ι → ℤ × (S → Fin n → ℤ))
    (x : S × Bool) (k : Fin n) :
    cocharExtend (∑ i ∈ s, a i) x k = ∑ i ∈ s, cocharExtend (a i) x k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cocharExtend]
  | insert b s hb ih => rw [Finset.sum_insert hb, cocharExtend_add, ih, Finset.sum_insert hb]

/-- The extended coordinates of the pullback `G^* a` are those of `a` moved by `G`. -/
theorem cocharExtend_cocharPullback (G : CMPerm S) (a : ℤ × (S → Fin n → ℤ)) (x : S × Bool)
    (k : Fin n) :
    cocharExtend (cocharPullback n G a) x k =
      cocharExtend a ((G : Equiv.Perm (S × Bool)) x) k := by
  have key : ∀ τ k, cocharExtend (cocharPullback n G a) (τ, true) k =
      cocharExtend a ((G : Equiv.Perm (S × Bool)) (τ, true)) k := by
    intro τ k
    rw [CMPerm.apply_eq G τ true]
    simp only [cocharExtend, cocharPullback_apply, CMPerm.base_apply, CMPerm.baseFun]
    generalize CMPerm.crosses G τ = c
    cases c <;> simp
  rcases x with ⟨τ, b⟩
  cases b
  · have hs : ((τ, false) : S × Bool) = cmSwap S (τ, true) := rfl
    rw [hs, CMPerm.apply_cmSwap, cocharExtend_cmSwap, cocharExtend_cmSwap, key]
    simp [cocharExtend, cocharPullback_apply]
  · exact key τ k

end Exponents

section Labelled

variable {E : Type u} {K : Type v}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable {n p : ℕ} [Fact p.Prime] {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

/-- The labelled exponents of a Frobenius pullback are those of the cocharacter at the
Frobenius-moved label. -/
theorem labelledExponent_cocharPullback_pow (a : Cocharacter E n) (u : ℕ) (i : K →+* ℂ)
    (k : Fin n) :
    labelledExponent hΦ (cocharPullback n (frobeniusCMPerm hΦ θ ^ u) a) i k =
      labelledExponent hΦ a ((frobeniusPerm K p θ ^ u) i) k := by
  rw [labelledExponent, cocharExtend_cocharPullback, frobeniusCMPerm, ofEmbeddingPerm_pow_apply,
    Equiv.apply_symm_apply, labelledExponent]

/-- The labelled exponents of the norm of a cocharacter are the sums of its labelled exponents
along the Frobenius orbit. -/
theorem labelledExponent_normCochar (a : Cocharacter E n) (f : ℕ) (i : K →+* ℂ) (k : Fin n) :
    labelledExponent hΦ (normCochar n (frobeniusCMPerm hΦ θ) f a) i k =
      ∑ u ∈ Finset.range f, labelledExponent hΦ a ((frobeniusPerm K p θ ^ u) i) k := by
  rw [labelledExponent, normCochar, cocharExtend_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact labelledExponent_cocharPullback_pow hΦ a u i k

theorem normCochar_fst (G : CMPerm (E →+* ℝ)) (f : ℕ) (a : Cocharacter E n) :
    (normCochar n G f a).1 = f * a.1 := by
  rw [normCochar, Prod.fst_sum]
  simp [cocharPullback_apply]

end Labelled

section SatakeCoefficients

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {D : TestDatum.{u, v, w, uU} c θ nfun j}

private local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

omit [IsScalarTower E K A] in
/-- The base change homomorphism of a spherical base change datum on the Iwasawa exponents:
the pushforward of `B.hom f` along the base exponents is the pushforward of `f` along the
norms of the extension exponents. The normalizing powers of `√p` cancel by
`twoRhoPairing_normCochar`. -/
theorem SphericalBaseChange.mapDomain_baseExponent (B : SphericalBaseChange hΦ D)
    (f : LevelHecke.LevelHeckeAlgebra ℚ D.extensionSubgroup) :
    (B.hom f).val.mapDomain B.baseIwasawa.exponent =
      f.val.mapDomain (normCochar n (frobeniusCMPerm hΦ θ) (localDegree p θ nfun * j) ∘
        B.extensionIwasawa.exponent) :=
  B.mapDomain_baseExponent_of_satake_eq f

omit [IsScalarTower E K A] in
/-- Weighted sums of `B.hom f` over the base exponents are the weighted sums of `f` over the
norms of the extension exponents. -/
theorem SphericalBaseChange.sum_hom_weight (B : SphericalBaseChange hΦ D)
    (f : LevelHecke.LevelHeckeAlgebra ℚ D.extensionSubgroup) (W : Cocharacter E n → ℂ) :
    ((B.hom f).val.sum fun q z => (z : ℂ) * W (B.baseIwasawa.exponent q)) =
      f.val.sum fun q z => (z : ℂ) *
        W (normCochar n (frobeniusCMPerm hΦ θ) (localDegree p θ nfun * j)
          (B.extensionIwasawa.exponent q)) := by
  rw [← sum_weighted_mapDomain, B.mapDomain_baseExponent, sum_weighted_mapDomain]
  rfl

end SatakeCoefficients

section Ord

variable {p : ℕ} [Fact p.Prime]

/-- In a `p`-adic field with ramification index one, `p ^ k` has order `k`. -/
theorem ord_prime_zpow {F : PadicField.{uU} p}
    (hF : F.canonicalTopologicalData.ramificationIndex = 1) (k : ℤ) :
    F.canonicalTopologicalData.ord ((p : F.Carrier) ^ k) = k := by
  rw [PadicField.TopologicalData.ord_zpow, ← PadicField.TopologicalData.ramificationIndex_cast,
    hF, Nat.cast_one, mul_one]

end Ord

section BaseIwasawa

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)
variable (C : GeometricChart c θ) (hsplit : IsSplitAbovePrime E K p)

attribute [local instance] splitGeometricBaseAlgebra

omit [Module.Finite ℚ A] in
/-- The chart at the place of a label, mapped by the label's place embedding, is the geometric
chart at the label. -/
theorem chartEquiv_map_labelAlgHom (x : BaseField p ⊗[ℚ] A) (i : K →+* ℂ)
    {w : FinitePlacesAbove K (rationalPrimePlace p)} (h : harrisPlace p θ i = w) :
    (chartEquiv c.charts x w).map (labelAlgHom C (Nat.succ_pos r) i h) =
      C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p) x) i := by
  subst h
  exact (C.extendsChart x i).symm

/-- The coordinate of a point at an upper place, mapped by the place embedding of the chosen
label, is the geometric chart of the point at that label. -/
theorem baseCoordinates_fst_map (g : LocalPoints σ (rationalPrimePlace p))
    (w : UpperPlace E K p) :
    (((baseCoordinates c hsplit g).1 w).val :
        Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.1.adicCompletion K)).map
        (placeLabelAlgHom C (Nat.succ_pos r) w.1) =
      pointMatrices C (baseEmbedding p) g (placeLabel p θ w.1) := by
  rw [baseCoordinates_apply, baseCoordinatesMulEquiv_fst_val]
  exact chartEquiv_map_labelAlgHom C _ _ _

/-- An Iwasawa representative `t u` of a cocharacter `a` has upper triangular coordinates at
each upper place `w`, with diagonal `p ^ a_{ℓ_w, k}` for the chosen label `ℓ_w` of `w`. -/
theorem baseCoordinates_iwasawa_fst {a : Cocharacter E (r + 1)}
    {t u : LocalPoints σ (rationalPrimePlace p)}
    (ht : IsCocharacterPoint hΦ C (baseEmbedding p) a t)
    (hu : IsUpperUnipotent C (baseEmbedding p) u) (w : UpperPlace E K p) :
    ((baseCoordinates c hsplit (t * u)).1 w).val.IsUpperTriangular ∧
      ∀ k, ((baseCoordinates c hsplit (t * u)).1 w).val k k =
        (p : (splitPlaceField w.1).Carrier) ^ labelledExponent hΦ a (placeLabel p θ w.1) k := by
  let ι := placeLabelAlgHom C (Nat.succ_pos r) w.1
  have hι : Function.Injective ι := ι.toRingHom.injective
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) (w.1.1.adicCompletion K) :=
    ((baseCoordinates c hsplit (t * u)).1 w).val
  have hent (k l : Fin (r + 1)) : ι (M k l) =
      (p : PadicAlgCl p) ^ labelledExponent hΦ a (placeLabel p θ w.1) k *
        pointMatrices C (baseEmbedding p) u (placeLabel p θ w.1) k l := by
    have h : ι (M k l) = pointMatrices C (baseEmbedding p) (t * u) (placeLabel p θ w.1) k l :=
      congrFun (congrFun (baseCoordinates_fst_map C hsplit (t * u) w) k) l
    rw [h, pointMatrices_mul, cocharacterPoint_coordinates hΦ C (baseEmbedding p) ht,
      Matrix.diagonal_mul]
  refine ⟨fun k l hlk => hι (show ι (M k l) = ι 0 from ?_), fun k => hι
    (show ι (M k k) = ι ((p : w.1.1.adicCompletion K) ^
      labelledExponent hΦ a (placeLabel p θ w.1) k) from ?_)⟩
  · rw [hent, hu.2.2 _ k l hlk, mul_zero, map_zero]
  · rw [hent, hu.2.1, mul_one, map_zpow₀, map_natCast]

/-- The multiplier coordinate of an Iwasawa representative `t u` of `a` is `p ^ a_0`. -/
theorem baseCoordinates_iwasawa_snd {a : Cocharacter E (r + 1)}
    {t u : LocalPoints σ (rationalPrimePlace p)}
    (ht : IsCocharacterPoint hΦ C (baseEmbedding p) a t)
    (hu : IsUpperUnipotent C (baseEmbedding p) u) (k l : Fin 1) :
    (baseCoordinates c hsplit (t * u)).2.val k l =
      (p : (PadicField.rational p).Carrier) ^ a.1 := by
  have hm : ((t * u).1.2 : BaseField p) = (p : BaseField p) ^ a.1 := by
    change ((AlgebraInvolution.Points.multiplier σ.rationalInvolution (BaseField p) (t * u) :
      (BaseField p)ˣ) : BaseField p) = _
    rw [map_mul, hu.1, mul_one]
    apply (baseEmbedding p).injective
    rw [map_zpow₀, map_natCast]
    exact ht.1
  rw [baseCoordinates_apply, baseCoordinatesMulEquiv_snd_val, hm, Subsingleton.elim k l]
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, map_zpow₀, map_natCast]
  rfl

end BaseIwasawa

section BaseSection

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)
variable (C : GeometricChart c θ) (hsplit : IsSplitAbovePrime E K p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable (r) in
/-- The product of the normalized spherical sections of the factors of
`Π_{w upper} GL_{r+1}(K_w) × GL_1(ℚ_p)`, with parameters `z_w` and `z₁`. -/
def splitBaseSection (z : UpperPlace E K p → Fin (r + 1) → ℂˣ) (z₁ : Fin 1 → ℂˣ)
    (x : (∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) ×
      GeneralLinear 1 (PadicField.rational p).Carrier) : ℂ :=
  (∏ w, sphericalPrincipalSeriesSection (splitPlaceField w.1) (z w) (x.1 w)) *
    sphericalPrincipalSeriesSection (PadicField.rational p) z₁ x.2

/-- The product section is right invariant under the product of the spherical subgroups. -/
theorem splitBaseSection_mul_right (z : UpperPlace E K p → Fin (r + 1) → ℂˣ) (z₁ : Fin 1 → ℂˣ)
    (x y : (∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) ×
      GeneralLinear 1 (PadicField.rational p).Carrier)
    (hy : (∀ w, y.1 w ∈ sphericalSubgroup (splitPlaceField w.1) r) ∧
      y.2 ∈ sphericalSubgroup (PadicField.rational p) 0) :
    splitBaseSection r z z₁ (x * y) = splitBaseSection r z z₁ x := by
  unfold splitBaseSection
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    exact sphericalPrincipalSeriesSection_rightInvariant (splitPlaceField w.1) (z w) (x.1 w)
      ⟨y.1 w, hy.1 w⟩
  · exact sphericalPrincipalSeriesSection_rightInvariant (PadicField.rational p) z₁ x.2 ⟨y.2, hy.2⟩

variable (θ) in
/-- The value of the product section on the Iwasawa representatives of a cocharacter `a`: the
product over the upper places `w` of the section weights of the labelled exponents of `a` at the
chosen labels `ℓ_w`, times the section weight of the multiplier exponent. -/
def splitBaseWeight (z : UpperPlace E K p → Fin (r + 1) → ℂˣ) (z₁ : Fin 1 → ℂˣ)
    (a : Cocharacter E (r + 1)) : ℂ :=
  (∏ w : UpperPlace E K p,
      sphericalSectionWeight (splitPlaceField w.1).canonicalTopologicalData.residueCardinality (z w)
        (fun k => labelledExponent hΦ a (placeLabel p θ w.1) k)) *
    sphericalSectionWeight (PadicField.rational p).canonicalTopologicalData.residueCardinality z₁
      (fun _ => a.1)

/-- When `p` is unramified in `K`, the product section at a representative of a coset of the
hyperspecial level is the base weight of the coset's Iwasawa exponent. -/
theorem splitBaseSection_out (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (I : IwasawaExponents hΦ C (baseEmbedding p) c.level)
    (z : UpperPlace E K p → Fin (r + 1) → ℂˣ) (z₁ : Fin 1 → ℂˣ)
    (q : LocalPoints σ (rationalPrimePlace p) ⧸ c.level) :
    splitBaseSection r z z₁ (baseCoordinates c hsplit q.out) =
      splitBaseWeight θ hΦ z z₁ (I.exponent q) := by
  obtain ⟨t, u, ht, hu, hq⟩ := (I.exponent_spec q (I.exponent q)).mp rfl
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul c.level (t * u)
  have hq' : q.out = t * u * k := by rw [hq]; exact hk
  rw [hq', map_mul, splitBaseSection_mul_right _ _ _ _
    ((baseCoordinates_mem_level_iff C hsplit _).mp k.2)]
  unfold splitBaseSection splitBaseWeight
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    obtain ⟨hup, hdiag⟩ := baseCoordinates_iwasawa_fst hΦ C hsplit ht hu w
    refine sphericalPrincipalSeriesSection_of_isUpperTriangular _ r (z w) _ hup _ fun k => ?_
    rw [hdiag k]
    exact ord_prime_zpow (splitPlaceField_ramificationIndex w.1 hunr
      (placeLabelAlgHom C (Nat.succ_pos r) w.1) (placeLabelAlgHom_mem_iff C _ w.1)) _
  · refine sphericalPrincipalSeriesSection_of_isUpperTriangular _ 0 z₁ _
      (fun k l hlk => absurd hlk (by rw [show k = l from Fin.ext (by omega)]; exact lt_irrefl _))
      _ fun k => ?_
    rw [baseCoordinates_iwasawa_snd hΦ C hsplit ht hu k k]
    exact ord_prime_zpow rational_canonical_ramificationIndex _

attribute [local instance] baseField_properSpace

local instance splitGeneralLinearSecondCountable' (F : PadicField.{uU} p) (m : ℕ) :
    SecondCountableTopology (GeneralLinear m F.Carrier) :=
  padicGeneralLinear_secondCountable F m

/-- The product of the normalized spherical Haar measures is a Haar measure. -/
theorem baseProductHaar_isHaarMeasure :
    (baseProductHaar (E := E) (K := K) (p := p) (r := r)).IsHaarMeasure := by
  unfold baseProductHaar
  have : ∀ w : UpperPlace E K p, LocallyCompactSpace
      (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) := fun w =>
    (splitPlaceField w.1).canonicalGeneralLinearLocallyCompactSpace (r + 1)
  have : LocallyCompactSpace (GeneralLinear 1 (PadicField.rational p).Carrier) :=
    (PadicField.rational p).canonicalGeneralLinearLocallyCompactSpace 1
  have h1 : (Measure.pi fun w : UpperPlace E K p =>
      sphericalHaar (splitPlaceField w.1) r).IsHaarMeasure := inferInstance
  infer_instance

/-- When `p` is unramified in `K` and the level is open, the integral of a spherical Hecke
function of a split chart, in product coordinates, against the product section is the sum of its
coefficients weighted by the base weights of the Iwasawa exponents. -/
theorem integral_complexHeckeFunction_splitBaseSection
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (hopen : IsOpen (c.level : Set (LocalPoints σ (rationalPrimePlace p))))
    (I : IwasawaExponents hΦ C (baseEmbedding p) c.level)
    (f : LevelHecke.LevelHeckeAlgebra ℚ c.level)
    (z : UpperPlace E K p → Fin (r + 1) → ℂˣ) (z₁ : Fin 1 → ℂˣ) :
    ∫ x, complexHeckeFunction f ((baseCoordinates c hsplit).symm x) * splitBaseSection r z z₁ x
        ∂(baseProductHaar p E K r) =
      f.val.sum fun q a => (a : ℂ) * splitBaseWeight θ hΦ z z₁ (I.exponent q) := by
  have := baseField_locallyCompactSpace p
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution (BaseField p)
  have := points_secondCountableTopology σ.rationalInvolution (BaseField p)
  have := baseProductHaar_isHaarMeasure (E := E) (K := K) (p := p) (r := r)
  let ν := Measure.map (baseCoordinates c hsplit).symm (baseProductHaar p E K r)
  have : ν.IsHaarMeasure := (baseCoordinates c hsplit).symm.isHaarMeasure_map _
  let e := (baseCoordinates c hsplit).symm.toHomeomorph.toMeasurableEquiv
  have h1 : ∫ x, complexHeckeFunction f ((baseCoordinates c hsplit).symm x) *
        splitBaseSection r z z₁ x ∂(baseProductHaar p E K r) =
      ∫ g, complexHeckeFunction f g * splitBaseSection r z z₁ (baseCoordinates c hsplit g) ∂ν := by
    rw [show ν = Measure.map e (baseProductHaar p E K r) from rfl, integral_map_equiv]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change _ = complexHeckeFunction f ((baseCoordinates c hsplit).symm x) *
      splitBaseSection r z z₁ (baseCoordinates c hsplit ((baseCoordinates c hsplit).symm x))
    rw [ContinuousMulEquiv.apply_symm_apply]
  rw [h1]
  unfold complexHeckeFunction
  rw [integral_cosetFunction_mul hopen ν (map_baseCoordinates_symm_level C hsplit hopen) f.val _
    fun g k hk => by
      rw [map_mul]
      exact splitBaseSection_mul_right _ _ _ _ ((baseCoordinates_mem_level_iff C hsplit k).mp hk)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [splitBaseSection_out hΦ C hsplit hunr I]

end BaseSection

section BaseHecke

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {D : TestDatum.{u, v, w, uU} c θ nfun j}
variable (hsplit : IsSplitAbovePrime E K p)

attribute [local instance] padicFieldCharZero
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

/-- The integral of the base change `f_j` of `φ_j` against the product section is the sum of the
coefficients of `φ_j` weighted by the base weights of the norms of the extension exponents. The
unramifiedness of `p` in `K` and the openness of the level come from `D.cmUnramified` and
`D.baseOpen`. -/
theorem integral_fj_splitBaseSection (B : SphericalBaseChange hΦ D)
    (z : UpperPlace E K p → Fin (r + 1) → ℂˣ) (z₁ : Fin 1 → ℂˣ) :
    ∫ x, complexHeckeFunction B.fj ((baseCoordinates c hsplit).symm x) * splitBaseSection r z z₁ x
        ∂(baseProductHaar p E K r) =
      D.phi.val.sum fun q a => (a : ℂ) * splitBaseWeight θ hΦ z z₁
        (normCochar (r + 1) (frobeniusCMPerm hΦ θ) (localDegree p θ nfun * j)
          (B.extensionIwasawa.exponent q)) := by
  rw [integral_complexHeckeFunction_splitBaseSection hΦ D.geometric hsplit D.cmUnramified D.baseOpen
    B.baseIwasawa]
  exact B.sum_hom_weight D.phi _

end BaseHecke

end Langlands.Shimura.KottwitzLocal
