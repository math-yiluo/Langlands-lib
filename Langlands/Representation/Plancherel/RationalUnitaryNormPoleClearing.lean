import Langlands.Representation.Plancherel.RationalUnitaryOperatorCancellation
import Langlands.Representation.Plancherel.RationalUnitaryPoleFactorization
import Langlands.Representation.Plancherel.LaurentRankOnePrimeDivisors
import Langlands.Representation.Plancherel.RationalUnramifiedFactorization
import Langlands.Representation.Plancherel.RationalUnramifiedCharacterCoordinates
import Mathlib.Algebra.Module.Submodule.Union

/-! # Clearing unitary poles from a norm identity -/

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry Topology
open Langlands.AlgebraicGeometry.PointTopology
open scoped NNReal CategoryTheory.MonObj BigOperators

namespace Langlands.Plancherel

open UnramifiedOperatorFamily

universe u uV uW uV' uW'

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local instance normPoleClearingPointTopology : TopologicalSpace (GroupScheme.rationalPoints G) :=
  rationalPointTopology F G.X

set_option hygiene false in
set_option quotPrecheck false in
local notation "R" => unramifiedRegularFunctions (fun a => (rationalNormCharacters G a).toMul)
set_option hygiene false in
set_option quotPrecheck false in
local notation "X" => unramifiedCharacters (fun a => (rationalNormCharacters G a).toMul)
set_option hygiene false in
set_option quotPrecheck false in
local notation "Xu" => unitaryUnramifiedCharacters (fun a => (rationalNormCharacters G a).toMul)

variable (hG : GroupScheme.IsConnectedReductive G)

/-! ### Simple root factors -/

namespace RationalUnitaryBasisPole

/-- The basis-coordinate root of a supplied pole, without its multiplicity. -/
def root (r : RationalUnitaryBasisPole G) : R :=
  rationalUnramifiedBasisCoordinateRoot G r.basis (Circle.toUnits r.value)

/-- The same root with multiplicity one. -/
def simple (r : RationalUnitaryBasisPole G) : RationalUnitaryBasisPole G :=
  ⟨r.dimension, r.basis, r.value, 1⟩

theorem factor_eq_root_pow (r : RationalUnitaryBasisPole G) :
    r.factor G = r.root G ^ r.multiplicity := rfl

theorem simple_factor (r : RationalUnitaryBasisPole G) :
    (r.simple G).factor G = r.root G := pow_one _

/-- Every basis-coordinate root is a prime element of the regular functions. -/
theorem root_prime (r : RationalUnitaryBasisPole G) : Prime (r.root G) := by
  change Prime (rationalUnramifiedBasisLaurentEquiv G r.basis
    (finiteLaurentCoordinateRoot r.dimension (Circle.toUnits r.value)))
  exact (MulEquiv.prime_iff (rationalUnramifiedBasisLaurentEquiv G r.basis)).mpr
    (finiteLaurentCoordinateRoot_prime r.dimension (Circle.toUnits r.value))

end RationalUnitaryBasisPole

/-- Split every supplied root power into copies of its root with multiplicity one. -/
def rationalUnitarySimplePoles (rs : List (RationalUnitaryBasisPole G)) :
    List (RationalUnitaryBasisPole G) :=
  rs.flatMap (fun r => List.replicate r.multiplicity (r.simple G))

theorem rationalUnitaryPoleProduct_simplePoles (rs : List (RationalUnitaryBasisPole G)) :
    rationalUnitaryPoleProduct G (rationalUnitarySimplePoles G rs) =
      rationalUnitaryPoleProduct G rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h : rationalUnitaryPoleProduct G (rationalUnitarySimplePoles G (r :: rs)) =
        (r.simple G).factor G ^ r.multiplicity *
          rationalUnitaryPoleProduct G (rationalUnitarySimplePoles G rs) := by
      simp only [rationalUnitarySimplePoles, rationalUnitaryPoleProduct, List.flatMap_cons,
        List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    rw [h, ih, RationalUnitaryBasisPole.simple_factor]
    rfl

theorem multiplicity_of_mem_simplePoles {rs : List (RationalUnitaryBasisPole G)}
    {r : RationalUnitaryBasisPole G} (hr : r ∈ rationalUnitarySimplePoles G rs) :
    r.factor G = r.root G := by
  obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp hr
  rw [(List.mem_replicate.mp hs).2]
  exact RationalUnitaryBasisPole.simple_factor G s

/-! ### Division of whole operators by roots -/

section Division

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- `a` divides every scalar linear test of every vector of the operator family `N`. -/
def TestDivides (a : R) (N : X → V →ₗ[ℂ] W) : Prop :=
  ∀ (v : V) (ℓ : W →ₗ[ℂ] ℂ), ∃ c : R, ∀ z : X, a.val z * c.val z = ℓ (N z v)

include hG in
/-- A nonzero regular scalar dividing all tests divides the polynomial operator. -/
theorem exists_quotient_of_testDivides (a : R) (ha : a ≠ 0) (N : X → V →ₗ[ℂ] W)
    (hN : IsPolynomialOperatorOn Set.univ (fun z => N z.val)) (h : TestDivides G a N) :
    ∃ N' : X → V →ₗ[ℂ] W, IsPolynomialOperatorOn Set.univ (fun z => N' z.val) ∧
      ∀ z, N z = a.val z • N' z := by
  have hd : Dense {z : (Set.univ : Set X) | a.val z.val ≠ 0} :=
    rationalUnramifiedRegular_dense_nonzero_on_open G
      (continuous_rationalValuationImageProjection G) hG a ha isOpen_univ
  obtain ⟨Q, hQ, he⟩ := exists_polynomial_operator_quotient_of_linear_tests a hd
    (fun z : (Set.univ : Set X) => N z.val) hN (fun v ℓ => by
      obtain ⟨c, hc⟩ := h v ℓ
      exact ⟨c, fun z => hc z.val⟩)
  exact ⟨fun z => Q ⟨z, Set.mem_univ _⟩, hQ, fun z => he ⟨z, Set.mem_univ _⟩⟩

include hG in
/-- Remove roots dividing the operator until no remaining root divides it. -/
theorem exists_minimal_poleQuotient (rs : List (RationalUnitaryBasisPole G))
    (N : X → V →ₗ[ℂ] W) (hN : IsPolynomialOperatorOn Set.univ (fun z => N z.val)) :
    ∃ (qs ts : List (RationalUnitaryBasisPole G)) (N₁ : X → V →ₗ[ℂ] W),
      (∀ r ∈ qs, r ∈ rs) ∧
      rationalUnitaryPoleProduct G rs =
        rationalUnitaryPoleProduct G qs * rationalUnitaryPoleProduct G ts ∧
      IsPolynomialOperatorOn Set.univ (fun z => N₁ z.val) ∧
      (∀ z, N z = (rationalUnitaryPoleProduct G ts).val z • N₁ z) ∧
      ∀ r ∈ qs, ¬ TestDivides G (r.factor G) N₁ := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, rs.length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing rs N with
  | _ n ih =>
    by_cases hex : ∃ r ∈ rs, TestDivides G (r.factor G) N
    · obtain ⟨r, hr, hdiv⟩ := hex
      obtain ⟨N', hN', he⟩ := exists_quotient_of_testDivides G hG (r.factor G)
        (r.factor_ne_zero G hG) N hN hdiv
      have hpos : 0 < rs.length := List.length_pos_of_mem hr
      have hlen : (rs.erase r).length < n := by
        rw [List.length_erase_of_mem hr, ← hn]
        omega
      obtain ⟨qs, ts, N₁, hsub, hprod, hN₁, hNeq, hmin⟩ :=
        ih _ hlen (rs.erase r) N' hN' rfl
      refine ⟨qs, r :: ts, N₁, fun s hs => List.mem_of_mem_erase (hsub s hs), ?_, hN₁,
        ?_, hmin⟩
      · have he' := List.prod_map_erase (fun s => s.factor G) hr
        calc rationalUnitaryPoleProduct G rs
            = r.factor G * rationalUnitaryPoleProduct G (rs.erase r) := he'.symm
          _ = rationalUnitaryPoleProduct G qs * (r.factor G * rationalUnitaryPoleProduct G ts) := by
              rw [hprod]
              ring
          _ = rationalUnitaryPoleProduct G qs * rationalUnitaryPoleProduct G (r :: ts) := rfl
      · intro z
        rw [he z, hNeq z, smul_smul]
        congr 1
    · push Not at hex
      refine ⟨rs, [], N, fun r hr => hr, ?_, hN, fun z => ?_, hex⟩
      · simp [rationalUnitaryPoleProduct]
      · simp [rationalUnitaryPoleProduct]

end Division

/-! ### A single test coprime to every root -/

section Avoidance

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- The vectors all of whose scalar tests are divisible by `a`. -/
def testDivisibleVectors (a : R) (N : X → V →ₗ[ℂ] W) : Submodule ℂ V where
  carrier := {v | ∀ ℓ : W →ₗ[ℂ] ℂ, ∃ c : R, ∀ z : X, a.val z * c.val z = ℓ (N z v)}
  add_mem' := by
    intro v w hv hw ℓ
    obtain ⟨c, hc⟩ := hv ℓ
    obtain ⟨c', hc'⟩ := hw ℓ
    refine ⟨c + c', fun z => ?_⟩
    change a.val z * (c.val z + c'.val z) = ℓ (N z (v + w))
    rw [map_add, map_add, mul_add, hc, hc']
  zero_mem' := fun ℓ => ⟨0, fun z => by
    change a.val z * 0 = ℓ (N z 0)
    simp⟩
  smul_mem' := by
    intro s v hv ℓ
    obtain ⟨c, hc⟩ := hv ℓ
    refine ⟨s • c, fun z => ?_⟩
    change a.val z * (s * c.val z) = ℓ (N z (s • v))
    rw [map_smul, map_smul, ← hc, smul_eq_mul]
    ring

/-- The linear tests of a vector family that are divisible by `a`. -/
def testDivisibleFunctionals (a : R) (f : X → W) : Submodule ℂ (W →ₗ[ℂ] ℂ) where
  carrier := {ℓ | ∃ c : R, ∀ z : X, a.val z * c.val z = ℓ (f z)}
  add_mem' := by
    intro ℓ ℓ' hℓ hℓ'
    obtain ⟨c, hc⟩ := hℓ
    obtain ⟨c', hc'⟩ := hℓ'
    refine ⟨c + c', fun z => ?_⟩
    change a.val z * (c.val z + c'.val z) = (ℓ + ℓ') (f z)
    rw [LinearMap.add_apply, mul_add, hc, hc']
  zero_mem' := ⟨0, fun z => by
    change a.val z * 0 = (0 : W →ₗ[ℂ] ℂ) (f z)
    simp⟩
  smul_mem' := by
    intro s ℓ hℓ
    obtain ⟨c, hc⟩ := hℓ
    refine ⟨s • c, fun z => ?_⟩
    change a.val z * (s * c.val z) = (s • ℓ) (f z)
    rw [LinearMap.smul_apply, ← hc, smul_eq_mul]
    ring

/-- If no root of a finite list divides a polynomial operator, one vector and one linear
test give a scalar polynomial divisible by none of these roots. -/
theorem exists_test_not_dvd (qs : List (RationalUnitaryBasisPole G)) (N : X → V →ₗ[ℂ] W)
    (hN : IsPolynomialOperatorOn Set.univ (fun z => N z.val))
    (hmin : ∀ r ∈ qs, ¬ TestDivides G (r.factor G) N) :
    ∃ (v : V) (p : R), (∃ ℓ : W →ₗ[ℂ] ℂ, ∀ z, ℓ (N z v) = p.val z) ∧
      ∀ r ∈ qs, ¬ (r.factor G ∣ p) := by
  let P₁ : Fin qs.length → Submodule ℂ V := fun i => testDivisibleVectors G ((qs.get i).factor G) N
  have h₁ : ∀ i, P₁ i ≠ ⊤ := by
    intro i hi
    apply hmin (qs.get i) (List.get_mem qs i)
    intro v
    have hv : v ∈ P₁ i := hi ▸ Submodule.mem_top
    exact hv
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P₁ h₁
  let P₂ : Fin qs.length → Submodule ℂ (W →ₗ[ℂ] ℂ) :=
    fun i => testDivisibleFunctionals G ((qs.get i).factor G) (fun z => N z v)
  have h₂ : ∀ i, P₂ i ≠ ⊤ := by
    intro i hi
    apply hv i
    intro ℓ
    have hℓ : ℓ ∈ P₂ i := hi ▸ Submodule.mem_top
    exact hℓ
  obtain ⟨ℓ, hℓ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P₂ h₂
  obtain ⟨p, hp⟩ := (isPolynomialOn_scalar_iff _).mp ((hN v).linearMap ℓ)
  refine ⟨v, p, ⟨ℓ, fun z => hp ⟨z, Set.mem_univ _⟩⟩, ?_⟩
  intro r hr hdvd
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
  obtain ⟨c, hc⟩ := hdvd
  apply hℓ i
  refine ⟨c, fun z => ?_⟩
  rw [hi]
  have hz := hp ⟨z, Set.mem_univ _⟩
  change (r.factor G).val z * c.val z = ℓ (N z v)
  rw [hz, hc]
  rfl

end Avoidance

/-! ### The squared root product divides the scalar numerator -/

section Square

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W]

set_option hygiene false in
local notation "uz" => unitaryToUnramified G z

include hG in
/-- Let no root of the simple list `qs` divide the polynomial operator `N₁`. If the
scalar numerator times the squared norm of `N₁` is bounded by the square of the root
product times a fixed regular function on a dense unitary set, the squared root product
divides the numerator. -/
theorem sq_dvd_of_minimal_bound
    (qs : List (RationalUnitaryBasisPole G)) (hsimple : ∀ r ∈ qs, r.factor G = r.root G)
    (N₁ : X → V →ₗ[ℂ] W) (hN₁ : IsPolynomialOperatorOn Set.univ (fun z => N₁ z.val))
    (hmin : ∀ r ∈ qs, ¬ TestDivides G (r.factor G) N₁)
    (n e : R) (D : Set Xu) (hD : Dense D)
    (hbound : ∀ v, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ D,
      ‖n.val uz‖ * ‖N₁ uz v‖ ^ 2 ≤
        C * ‖(rationalUnitaryPoleProduct G qs ^ 2 * e).val uz‖) :
    rationalUnitaryPoleProduct G qs ^ 2 ∣ n := by
  let hp := continuous_rationalValuationImageProjection G
  let := rationalUnramifiedRegularFunctions_isDomain G hp hG
  let := rationalUnramifiedRegularFunctions_uniqueFactorizationMonoid G hp hG
  obtain ⟨v, p, ⟨ℓ, hp⟩, hnd⟩ := exists_test_not_dvd G qs N₁ hN₁ hmin
  obtain ⟨Cℓ, hCℓ, htest⟩ := (hN₁ v).exists_linear_test_norm_bound ℓ
  obtain ⟨C, hC, hb⟩ := hbound v
  let Q := rationalUnitaryPoleProduct G qs
  -- the scalar numerator `n p²` as an operator on `ℂ`
  let Ns : X → ℂ →ₗ[ℂ] ℂ := fun z => (n * p ^ 2).val z • LinearMap.id
  have hNs : IsPolynomialOperatorOn Set.univ (fun z => Ns z.val) := by
    intro w
    exact (isPolynomialOn_const w).regular_smul (n * p ^ 2)
  have hQQ : rationalUnitaryPoleProduct G (qs ++ qs) = Q ^ 2 := by
    simp only [rationalUnitaryPoleProduct, List.map_append, List.prod_append, Q, sq]
  have hbound' : HasClearedUnitaryBound G Ns (rationalUnitaryPoleProduct G (qs ++ qs) * e) := by
    rw [hQQ]
    apply hasClearedUnitaryBound_of_dense G Ns hNs _ D hD
    intro w
    refine ⟨Cℓ ^ 2 * C * ‖w‖, by positivity, fun z hz => ?_⟩
    have h1 : ‖Ns uz w‖ = ‖n.val uz‖ * ‖p.val uz‖ ^ 2 * ‖w‖ := by
      change ‖(n * p ^ 2).val uz • w‖ = _
      rw [norm_smul]
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Pi.mul_apply, Pi.pow_apply, norm_mul,
        norm_pow]
    have h2 : ‖p.val uz‖ ≤ Cℓ * ‖N₁ uz v‖ := by
      rw [← hp]
      exact htest ⟨uz, Set.mem_univ _⟩
    have h3 : ‖p.val uz‖ ^ 2 ≤ Cℓ ^ 2 * ‖N₁ uz v‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [h1]
    calc ‖n.val uz‖ * ‖p.val uz‖ ^ 2 * ‖w‖
        ≤ ‖n.val uz‖ * (Cℓ ^ 2 * ‖N₁ uz v‖ ^ 2) * ‖w‖ := by gcongr
      _ = Cℓ ^ 2 * (‖n.val uz‖ * ‖N₁ uz v‖ ^ 2) * ‖w‖ := by ring
      _ ≤ Cℓ ^ 2 * (C * ‖(Q ^ 2 * e).val uz‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb z hz) (by positivity))
            (norm_nonneg _)
      _ = Cℓ ^ 2 * C * ‖w‖ * ‖(Q ^ 2 * e).val uz‖ := by ring
  obtain ⟨Qo, hQo, hQoe, -⟩ :=
    exists_polynomial_operator_quotient_of_unitary_pole_list G hG (qs ++ qs) Ns hNs e hbound'
  obtain ⟨g, hg⟩ := (isPolynomialOn_scalar_iff _).mp (hQo 1)
  have hmul : n * p ^ 2 = Q ^ 2 * g := by
    apply Subtype.ext
    funext z
    have h := congrArg (fun T : ℂ →ₗ[ℂ] ℂ => T 1) (hQoe z)
    change (n * p ^ 2).val z • (1 : ℂ) = _ at h
    rw [LinearMap.smul_apply, hQQ, hg ⟨z, Set.mem_univ _⟩, smul_eq_mul, smul_eq_mul,
      mul_one] at h
    change (n * p ^ 2).val z = (Q ^ 2 * g).val z
    rw [h]
    rfl
  have hQne : Q ^ 2 ≠ 0 := by
    apply pow_ne_zero
    change (qs.map (fun r => r.factor G)).prod ≠ 0
    apply List.prod_ne_zero
    intro h0
    obtain ⟨r, -, hr⟩ := List.mem_map.mp h0
    exact r.factor_ne_zero G hG hr
  refine UniqueFactorizationMonoid.dvd_of_dvd_mul_left_of_no_prime_factors (c := p ^ 2) hQne ?_
    ⟨g, hmul⟩
  intro π hπQ hπp hπ
  have hπQ' : π ∣ (qs.map (fun r => r.factor G)).prod := hπ.dvd_of_dvd_pow hπQ
  obtain ⟨x, hx, hπx⟩ := (hπ.dvd_prod_iff).mp hπQ'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  rw [hsimple r hr] at hπx
  have hassoc := hπ.associated_of_dvd (RationalUnitaryBasisPole.root_prime G r) hπx
  apply hnd r hr
  rw [hsimple r hr]
  exact hassoc.symm.dvd.trans (hπ.dvd_of_dvd_pow hπp)

end Square

/-! ### Clearing the poles of an operator family from its norm identity -/

section Clearing

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W]

set_option hygiene false in
local notation "uz" => unitaryToUnramified G z

include hG in
/-- **Pole clearing from a norm identity.** Let `N / b` be a rational operator family whose
denominator `b` has a unitary pole factorization. Suppose that on a dense set of unitary
parameters, where `b` does not vanish,
`|n(z)| ‖N(z) v‖² = c |d(z)| |b(z)|² σ(v)` for regular functions `n`, `d` and a nonnegative
source quantity `σ`. Then there is a product `Q` of unitary basis-coordinate roots such that
`Q²` divides `n`, and `Q N / b` has a polynomial numerator over the remainder of `b`, which
has no unitary zeros. -/
theorem exists_unitaryPoleClearing_of_normIdentity
    (N : X → V →ₗ[ℂ] W) (hN : IsPolynomialOperatorOn Set.univ (fun z => N z.val))
    (b : R) (f : RationalUnitaryPoleFactorization G b)
    (n d : R) (c : ℝ) (hc : 0 ≤ c) (σ : V → ℝ) (hσ : ∀ v, 0 ≤ σ v)
    (D : Set Xu) (hD : Dense D) (hbD : ∀ z ∈ D, b.val uz ≠ 0)
    (hid : ∀ z ∈ D, ∀ v,
      ‖n.val uz‖ * ‖N uz v‖ ^ 2 = c * ‖d.val uz‖ * ‖b.val uz‖ ^ 2 * σ v) :
    ∃ (qs : List (RationalUnitaryBasisPole G)) (N₁ : X → V →ₗ[ℂ] W),
      IsPolynomialOperatorOn Set.univ (fun z => N₁ z.val) ∧
      (∀ z, f.remainder.val z • (rationalUnitaryPoleProduct G qs).val z • N z =
        b.val z • N₁ z) ∧
      rationalUnitaryPoleProduct G qs ^ 2 ∣ n := by
  let rs := rationalUnitarySimplePoles G f.poles
  have hrs : rationalUnitaryPoleProduct G rs = rationalUnitaryPoleProduct G f.poles :=
    rationalUnitaryPoleProduct_simplePoles G f.poles
  obtain ⟨qs, ts, N₁, hsub, hprod, hN₁, hNeq, hmin⟩ :=
    exists_minimal_poleQuotient G hG rs N hN
  let Q := rationalUnitaryPoleProduct G qs
  let T := rationalUnitaryPoleProduct G ts
  let U := f.remainder
  have hb : b = Q * T * U := by
    rw [f.factorization, ← hrs, hprod]
  have hbz (z : X) : b.val z = Q.val z * T.val z * U.val z := by
    rw [hb]
    rfl
  refine ⟨qs, N₁, hN₁, fun z => ?_, ?_⟩
  · rw [hNeq z, smul_smul, smul_smul, hbz z]
    congr 1
    ring
  · apply sq_dvd_of_minimal_bound G hG qs (fun r hr => multiplicity_of_mem_simplePoles G
      (hsub r hr)) N₁ hN₁ hmin n (U ^ 2 * d) D hD
    intro v
    refine ⟨c * σ v, mul_nonneg hc (hσ v), fun z hz => le_of_eq ?_⟩
    have hTz : T.val uz ≠ 0 := by
      intro h0
      apply hbD z hz
      rw [hbz, h0, mul_zero, zero_mul]
    have h := hid z hz v
    rw [hNeq uz, LinearMap.smul_apply, norm_smul, hbz] at h
    have hT2 : ‖T.val uz‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hTz)
    have h' : ‖T.val uz‖ ^ 2 * (‖n.val uz‖ * ‖N₁ uz v‖ ^ 2) =
        ‖T.val uz‖ ^ 2 * (c * σ v * ‖(Q ^ 2 * (U ^ 2 * d)).val uz‖) := by
      have hval : (Q ^ 2 * (U ^ 2 * d)).val uz =
          Q.val uz ^ 2 * (U.val uz ^ 2 * d.val uz) := rfl
      rw [hval]
      simp only [norm_mul, norm_pow] at h ⊢
      linear_combination h
    exact mul_left_cancel₀ hT2 h'

/-- The cleared numerator of the first family bounds the squared root product by the
density: on the dense set, `|Q|² |d| / |n|` equals `‖N₁ v₀‖² / (c σ(v₀) |U|²)`. -/
private theorem rootProduct_sq_mul_eq
    (A Bq Nv Nw' Dd Bb Bb' N1 U c c' s0 sw : ℝ)
    (hBb : Bb ≠ 0) (hA : A ≠ 0)
    (h1 : U * Bq * Nv = Bb * N1)
    (h2 : A * Nv ^ 2 = c * Dd * Bb ^ 2 * s0)
    (h3 : A * Nw' ^ 2 = c' * Dd * Bb' ^ 2 * sw) :
    (Bq * Nw') ^ 2 * (c * s0 * U ^ 2) = c' * sw * Bb' ^ 2 * N1 ^ 2 := by
  have h1sq : U ^ 2 * Bq ^ 2 * Nv ^ 2 = Bb ^ 2 * N1 ^ 2 := by
    rw [← mul_pow, ← mul_pow, h1, mul_pow]
  have e1 : Bb ^ 2 * (Bq ^ 2 * c * Dd * s0 * U ^ 2 - A * N1 ^ 2) = 0 := by
    linear_combination (-(Bq ^ 2 * U ^ 2)) * h2 + A * h1sq
  have e1' : Bq ^ 2 * c * Dd * s0 * U ^ 2 = A * N1 ^ 2 := by
    have := (mul_eq_zero.mp e1).resolve_left (pow_ne_zero _ hBb)
    linarith
  have e2 : A * ((Bq * Nw') ^ 2 * (c * s0 * U ^ 2) - c' * sw * Bb' ^ 2 * N1 ^ 2) = 0 := by
    linear_combination (Bq ^ 2 * c * s0 * U ^ 2) * h3 + (c' * sw * Bb' ^ 2) * e1'
  have := (mul_eq_zero.mp e2).resolve_left hA
  linarith

include hG in
/-- **Clearing a second family with the same density.** Let `Q` clear the first family:
`U Q N = b N₁` with `U` free of unitary zeros, and let both families satisfy norm identities
with the same scalar `n / d` on a dense set of unitary parameters, the first one at a vector
with `σ(v₀) > 0`. Then `Q` also clears the unitary pole factors of the second family:
`U' Q N' = b' N₂` for a polynomial family `N₂`, where `U'` is the remainder of the pole
factorization of `b'`. So `Q N' / b' = N₂ / U'` is regular wherever `U'` is nonzero, in
particular at every unitary parameter. -/
theorem exists_unitaryPoleClearing_of_comparison
    (N : X → V →ₗ[ℂ] W) (b Q U : R) (hU : ∀ z : Xu, U.val (unitaryToUnramified G z) ≠ 0)
    (N₁ : X → V →ₗ[ℂ] W) (hN₁ : IsPolynomialOperatorOn Set.univ (fun z => N₁ z.val))
    (hclear : ∀ z, U.val z • Q.val z • N z = b.val z • N₁ z)
    (n d : R) (c : ℝ) (hc : 0 < c) (σ : V → ℝ) (v₀ : V) (hv₀ : 0 < σ v₀)
    {V' : Type uV'} [AddCommGroup V'] [Module ℂ V']
    {W' : Type uW'} [NormedAddCommGroup W'] [NormedSpace ℂ W']
    (N' : X → V' →ₗ[ℂ] W') (hN' : IsPolynomialOperatorOn Set.univ (fun z => N' z.val))
    (b' : R) (f' : RationalUnitaryPoleFactorization G b')
    (c' : ℝ) (hc' : 0 ≤ c') (σ' : V' → ℝ) (hσ' : ∀ w, 0 ≤ σ' w)
    (D : Set Xu) (hD : Dense D) (hbD : ∀ z ∈ D, b.val (unitaryToUnramified G z) ≠ 0)
    (hd : ∀ z : Xu, d.val (unitaryToUnramified G z) ≠ 0)
    (hid : ∀ z ∈ D, ‖n.val (unitaryToUnramified G z)‖ *
      ‖N (unitaryToUnramified G z) v₀‖ ^ 2 =
        c * ‖d.val (unitaryToUnramified G z)‖ * ‖b.val (unitaryToUnramified G z)‖ ^ 2 * σ v₀)
    (hid' : ∀ z ∈ D, ∀ w, ‖n.val (unitaryToUnramified G z)‖ *
      ‖N' (unitaryToUnramified G z) w‖ ^ 2 =
        c' * ‖d.val (unitaryToUnramified G z)‖ * ‖b'.val (unitaryToUnramified G z)‖ ^ 2 *
          σ' w) :
    ∃ N₂ : X → V' →ₗ[ℂ] W', IsPolynomialOperatorOn Set.univ (fun z => N₂ z.val) ∧
      ∀ z, f'.remainder.val z • Q.val z • N' z = b'.val z • N₂ z := by
  have hcoord := rationalCanonicalUnitaryUnramifiedCharacterCoordinates G hG
  have : CompactSpace Xu := hcoord.toHomeomorph.symm.compactSpace
  have hu : Continuous (unitaryToUnramified G) :=
    continuous_subtype_val.subtype_mk (fun z => z.property.1)
  -- uniform bounds on the compact unitary group
  have hN₁c : Continuous (fun z : Xu => ‖N₁ (unitaryToUnramified G z) v₀‖) :=
    ((continuous_of_polynomial_univ (fun z => N₁ z v₀) (hN₁ v₀)).comp hu).norm
  obtain ⟨M, hM⟩ := (isCompact_univ.image hN₁c).isBounded.bddAbove
  have hUc : Continuous (fun z : Xu => ‖U.val (unitaryToUnramified G z)‖) :=
    ((continuous_unramifiedRegularFunction _ U).comp hu).norm
  have hne : (Set.univ : Set Xu).Nonempty := ⟨1, Set.mem_univ _⟩
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn hne hUc.continuousOn
  set m := ‖U.val (unitaryToUnramified G z₀)‖ with hmdef
  have hm : 0 < m := norm_pos_iff.mpr (hU z₀)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨1, Set.mem_univ _, rfl⟩)
  -- the cleared bound for `Q N'`
  have hpoly : IsPolynomialOperatorOn Set.univ (fun z => Q.val z.val • N' z.val) := by
    intro w
    exact (hN' w).regular_smul Q
  have hbound : HasClearedUnitaryBound G (fun z => Q.val z • N' z) b' := by
    apply hasClearedUnitaryBound_of_dense G _ hpoly b' D hD
    intro w
    let K := Real.sqrt (c' * σ' w / (c * σ v₀)) * M / m
    have hK : 0 ≤ K := by positivity
    refine ⟨K, hK, fun z hz => ?_⟩
    set y := unitaryToUnramified G z
    have hbz := hbD z hz
    have hA : ‖n.val y‖ ≠ 0 := by
      intro h0
      have h := hid z hz
      rw [h0, zero_mul] at h
      have : 0 < c * ‖d.val y‖ * ‖b.val y‖ ^ 2 * σ v₀ := by
        have := norm_pos_iff.mpr (hd z)
        have := norm_pos_iff.mpr hbz
        positivity
      linarith
    have h1 : ‖U.val y‖ * ‖Q.val y‖ * ‖N y v₀‖ = ‖b.val y‖ * ‖N₁ y v₀‖ := by
      have := congrArg (fun T : V →ₗ[ℂ] W => ‖T v₀‖) (hclear y)
      simpa only [LinearMap.smul_apply, norm_smul, mul_assoc] using this
    have key := rootProduct_sq_mul_eq ‖n.val y‖ ‖Q.val y‖ ‖N y v₀‖ ‖N' y w‖ ‖d.val y‖
      ‖b.val y‖ ‖b'.val y‖ ‖N₁ y v₀‖ ‖U.val y‖ c c' (σ v₀) (σ' w)
      (norm_ne_zero_iff.mpr hbz) hA h1 (hid z hz) (hid' z hz w)
    have hUy : m ≤ ‖U.val y‖ := hz₀ (Set.mem_univ z)
    have hN1y : ‖N₁ y v₀‖ ≤ M := hM ⟨z, Set.mem_univ _, rfl⟩
    have hcs : 0 < c * σ v₀ := mul_pos hc hv₀
    have hUpos : 0 < ‖U.val y‖ := hm.trans_le hUy
    -- `(‖Q‖ ‖N' w‖)² ≤ K² ‖b'‖²`
    have hsq : (‖Q.val y‖ * ‖N' y w‖) ^ 2 ≤ (K * ‖b'.val y‖) ^ 2 := by
      have hK2 : K ^ 2 = c' * σ' w / (c * σ v₀) * (M / m) ^ 2 := by
        have hs := Real.sq_sqrt (div_nonneg (mul_nonneg hc' (hσ' w)) hcs.le)
        calc K ^ 2 = Real.sqrt (c' * σ' w / (c * σ v₀)) ^ 2 * (M / m) ^ 2 := by
              simp only [K]
              ring
          _ = c' * σ' w / (c * σ v₀) * (M / m) ^ 2 := by rw [hs]
      have hlhs : (‖Q.val y‖ * ‖N' y w‖) ^ 2 =
          c' * σ' w / (c * σ v₀) * (‖N₁ y v₀‖ / ‖U.val y‖) ^ 2 * ‖b'.val y‖ ^ 2 := by
        field_simp
        linear_combination key
      rw [hlhs, mul_pow, hK2]
      have hratio : (‖N₁ y v₀‖ / ‖U.val y‖) ^ 2 ≤ (M / m) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact div_le_div₀ hM0 hN1y hm hUy
      have hcoef : 0 ≤ c' * σ' w / (c * σ v₀) :=
        div_nonneg (mul_nonneg hc' (hσ' w)) hcs.le
      gcongr
    have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
    simpa only [LinearMap.smul_apply, norm_smul] using hle
  rw [f'.factorization] at hbound
  obtain ⟨N₂, hN₂, he, -⟩ := exists_polynomial_operator_quotient_of_unitary_pole_list G hG
    f'.poles (fun z => Q.val z • N' z) hpoly f'.remainder hbound
  refine ⟨N₂, hN₂, fun z => ?_⟩
  have hb'z : b'.val z =
      (rationalUnitaryPoleProduct G f'.poles).val z * f'.remainder.val z :=
    congrArg (fun t => t.val z) f'.factorization
  rw [he z, smul_smul, hb'z]
  congr 1
  ring

end Clearing

end Langlands.Plancherel
