import Langlands.Algebra.HarishChandra.GenericRootArc
import Langlands.Algebra.HarishChandra.RootDenominatorRemoval
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Localizing a root chart
-/

namespace Langlands.Algebra.HarishChandra.RootArcLocalization

open MvPolynomial GenericRootArc RootExponentialChart PolynomialArc
open IsLocalization IsFractionRing
open scoped Matrix

noncomputable section

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
  (D : ι → Matrix ι ι k) (roots : List ι)

local notation "U" => MvPolynomial ι k

/-- The diagonal entry of the infinitesimal chart column at the generic
Cartan point. For an adjoint root direction this is the negative root value. -/
def rootFactor (i : ι) : U :=
  (matrices D (RingHom.id U) i *ᵥ base roots (RingHom.id U)) i

/-- Product of root values for the directions used in a chart. -/
def denominator (active : List ι) : U :=
  ∏ i ∈ active.toFinset, rootFactor D roots i

variable {A : Type*} [CommRing A] (f : MvPolynomial ι k →+* A)

theorem map_rootColumn (i j : ι) :
    f ((matrices D (RingHom.id U) i *ᵥ base roots (RingHom.id U)) j) =
      (matrices D f i *ᵥ base roots f) j := by
  have hm : (matrices D (RingHom.id U) i).map f = matrices D f i := by
    apply Matrix.ext
    intro a b
    rfl
  have hb : f ∘ base roots (RingHom.id U) = base roots f := by
    funext a
    by_cases ha : a ∈ roots <;> simp [base, ha]
  rw [f.map_mulVec, hm, hb]

theorem rootFactor_isHomogeneous (i : ι) :
    (rootFactor D roots i).IsHomogeneous 1 := by
  change IsWeightedHomogeneous (fun _ => 1) (rootFactor D roots i) 1
  unfold rootFactor Matrix.mulVec dotProduct
  apply IsWeightedHomogeneous.sum
  intro j _
  by_cases hj : j ∈ roots
  · simp [base, hj, isWeightedHomogeneous_zero]
  · change IsWeightedHomogeneous (fun _ => 1)
      (C (D i i j) * base roots (RingHom.id U) j) 1
    simpa [base, hj] using
      (isWeightedHomogeneous_X (R := k) (fun _ : ι => (1 : ℕ)) j).C_mul (D i i j)

omit [Fintype ι] [DecidableEq ι] in
private theorem prime_of_isHomogeneous_one {p : U} (hp : p.IsHomogeneous 1) (hne : p ≠ 0) :
    Prime p := by
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  apply irreducible_of_totalDegree_eq_one (hp.totalDegree hne)
  intro a ha
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hne
  obtain ⟨b, hb⟩ := ha m
  have hae : a ≠ 0 := by
    intro he
    exact hm (by rw [hb, he, zero_mul])
  exact isUnit_iff_ne_zero.mpr hae

theorem prime_rootFactor (i : ι) (hne : rootFactor D roots i ≠ 0) :
    Prime (rootFactor D roots i) :=
  prime_of_isHomogeneous_one (rootFactor_isHomogeneous D roots i) hne

variable [Algebra ℚ A]

/-- Inverting the product of active root values makes the corresponding
full or partial chart invertible at the generic arc. -/
theorem existsUnique_of_isUnit (N : ι → ℕ) (active : List ι) (ha : active.Nodup)
    (hdiag : ∀ i ∈ active, ∀ j,
      (matrices D (RingHom.id U) i *ᵥ base roots (RingHom.id U)) j =
        if j = i then rootFactor D roots i else 0)
    (hunit : IsUnit (f (denominator D roots active))) :
    ∃! z, Solves (matrices D f) N active (base roots f) (arc roots f) z := by
  classical
  have hu (i : ι) (hi : i ∈ active) : IsUnit (f (rootFactor D roots i)) := by
    rw [denominator, map_prod] at hunit
    exact IsUnit.prod_iff.mp hunit i (List.mem_toFinset.mpr hi)
  let u (i : ι) : Aˣ := if hi : i ∈ active then (hu i hi).unit else 1
  refine existsUnique_solves active ha (base roots f) u ?_ _
    (constantCoeff_arc roots f)
  intro i hi j
  rw [← map_rootColumn D roots f, hdiag i hi j]
  split_ifs with h
  · simp [u, hi]
  · exact map_zero f

theorem scale_rootFactor {w : ι → ℕ} {a : k}
    (hw : ∀ i, i ∉ roots → (2 : k) ^ w i = a) (i : ι) :
    scaleVariables (2 : k) w (rootFactor D roots i) = C a * rootFactor D roots i := by
  have hm : matrices D (scaleVariables (2 : k) w) i = matrices D (RingHom.id U) i := by
    apply Matrix.ext
    intro j l
    exact scaleVariables_C 2 w (D i j l)
  have hb : base roots (scaleVariables (2 : k) w) = (C a : U) • base roots (RingHom.id U) := by
    funext j
    by_cases hj : j ∈ roots <;>
      simp [base, hj, smul_eq_mul, hw]
  rw [rootFactor, map_rootColumn, hm, hb, Matrix.mulVec_smul]
  rfl

variable {S : Type*} [CommRing S] [Algebra (MvPolynomial ι k) S]

/-- A scaling of the Cartan variables by a common nonzero scalar extends to
the localization at the product of root values. -/
theorem exists_scaleVariables_away (active : List ι) [Away (denominator D roots active) S]
    {w : ι → ℕ} {a : k} (ha : a ≠ 0)
    (hw : ∀ i, i ∉ roots → (2 : k) ^ w i = a) :
    ∃ s : S →+* S, ∀ p : U, s (algebraMap U S p) =
      algebraMap U S (scaleVariables 2 w p) := by
  let g := (algebraMap U S).comp (scaleVariables (2 : k) w)
  have hunit : IsUnit (g (denominator D roots active)) := by
    have hprod := Away.algebraMap_isUnit (S := S) (denominator D roots active)
    rw [denominator, map_prod] at hprod
    rw [denominator, map_prod]
    apply IsUnit.prod_iff.mpr
    intro i hi
    change IsUnit (algebraMap U S (scaleVariables (2 : k) w (rootFactor D roots i)))
    rw [scale_rootFactor D roots hw, map_mul]
    exact ((isUnit_iff_ne_zero.mpr ha).map C |>.map (algebraMap U S)).mul
      (IsUnit.prod_iff.mp hprod i hi)
  exact ⟨Away.lift (denominator D roots active) hunit, fun p => Away.lift_eq _ hunit p⟩

variable {K : Type*} [Field K] [Algebra (MvPolynomial ι k) K]
  [IsFractionRing (MvPolynomial ι k) K]

theorem denominator_ne_zero (active : List ι)
    (hp : ∀ i ∈ active, Prime (rootFactor D roots i)) : denominator D roots active ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi => (hp i (List.mem_toFinset.mp hi)).ne_zero

theorem isUnit_denominator (active : List ι)
    (hp : ∀ i ∈ active, Prime (rootFactor D roots i)) :
    IsUnit (algebraMap U K (denominator D roots active)) :=
  isUnit_iff_ne_zero.mpr
    (fun h => denominator_ne_zero D roots active hp ((IsFractionRing.injective U K) (h.trans
      (map_zero (algebraMap U K)).symm)))

/-- A formal value over the full root localization has polynomial
coefficients when its image in the fraction field also comes from
localizations omitting each class of associated factors. -/
theorem coeff_mem_range_of_partial_arcs
    [Away (denominator D roots roots) S]
    (hp : ∀ i ∈ roots, Prime (rootFactor D roots i)) (F : PowerSeries S)
    (hLocal : ∀ i ∈ roots, ∃ (active : List ι) (hs : active.toFinset ⊆ roots.toFinset),
      (∀ j ∈ active, ¬ Associated (rootFactor D roots i) (rootFactor D roots j)) ∧
      ∃ (G : PowerSeries (Localization.Away (denominator D roots active))),
        PowerSeries.map (Away.lift (denominator D roots active)
          (isUnit_denominator (K := K) D roots active
            (fun j hj => hp j (List.mem_toFinset.mp (hs (List.mem_toFinset.mpr hj)))))) G =
        PowerSeries.map (Away.lift (denominator D roots roots)
          (isUnit_denominator (K := K) D roots roots hp)) F) :
    ∀ n : ℕ, PowerSeries.coeff n F ∈ Set.range (algebraMap U S) := by
  let j : S →+* K := Away.lift (denominator D roots roots)
    (isUnit_denominator D roots roots hp)
  intro n
  have hAll := exists_mul_pow_isInteger_of_away
    (denominator D roots roots) (isUnit_denominator (K := K) D roots roots hp)
    (PowerSeries.coeff n F)
  obtain ⟨p, hpj⟩ := isInteger_of_omitting_associated_factors roots.toFinset
    (rootFactor D roots) (fun i hi => hp i (List.mem_toFinset.mp hi))
    (j (PowerSeries.coeff n F)) hAll (fun i hi => by
      obtain ⟨active, hs, havoid, G, he⟩ := hLocal i (List.mem_toFinset.mp hi)
      refine ⟨active.toFinset, hs, fun l hl => havoid l (List.mem_toFinset.mp hl), ?_⟩
      have he' := congrArg (PowerSeries.coeff n) he
      simp only [PowerSeries.coeff_map] at he'
      rw [← he']
      exact exists_mul_pow_isInteger_of_away (denominator D roots active)
        (isUnit_denominator (K := K) D roots active (fun l hl =>
          hp l (List.mem_toFinset.mp (hs (List.mem_toFinset.mpr hl))))) (PowerSeries.coeff n G))
  have hj : Function.Injective j := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq
      (Submonoid.powers (denominator D roots roots)) j).2
    intro x y
    change _ = _ ↔ Away.lift _ _ _ = Away.lift _ _ _
    rw [Away.lift_eq, Away.lift_eq, (IsFractionRing.injective U K).eq_iff,
      (IsLocalization.injective S
        (powers_le_nonZeroDivisors_of_noZeroDivisors (denominator_ne_zero D roots roots hp))).eq_iff]
  use p
  apply hj
  exact (Away.lift_eq _ _ _).trans hpj

end
end Langlands.Algebra.HarishChandra.RootArcLocalization
