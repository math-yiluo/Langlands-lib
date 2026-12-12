import Langlands.Representation.RealReductive.DualTorusDifferenceLattice
import Langlands.Representation.RealReductive.ParabolicLeviCartanReflectionDescent
import Langlands.Representation.RealReductive.ReflectionCocycleRepresentative

/-! # Real descent of actions on a zero Levi Cartan -/

set_option autoImplicit false

noncomputable section

open Multiplicative
open scoped Matrix TensorProduct

namespace Langlands.RealReductive

open private not_coboundary_of_period
  from Langlands.Representation.RealReductive.ReflectionLatticeObstruction
open private complexTorusExp_surjective complexTorusPeriod_injective complexTorusExp_eq_one_iff
  complexTorusExp_half_period complexTorusConjugation complexTorusConjugation_involutive
  complexTorusConjugation_period complexTorusExp_conjugation complexTorusPeriod
  from Langlands.Representation.RealReductive.ReflectionTorusCoordinates
open private conj_monomial_of_real_unit splitPartExp_ad_cartan
  from Langlands.Representation.RealReductive.ParabolicLeviCartanReflectionDescent
open private includeRight_injective
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof

local notation "bar" => Units.map Complex.conjAe.toAlgHom.toMonoidHom

/-- The monomial at `-1` of an anti-invariant vector is a torus coboundary
exactly when the vector is in the difference lattice. -/
theorem mem_torusDifferenceLattice_iff_exists_coboundary {r : ℕ} {K : Type*} [Group K]
    (C : (Fin r → ℂˣ) →* K) (hC : Function.Injective C) (σ : K →* K)
    (S : Matrix (Fin r) (Fin r) ℤ) (hS : S * S = 1)
    (hconj : ∀ t : Fin r → ℂˣ, σ (C t) = C (fun i => ∏ k, bar (t k) ^ S i k))
    (a : Fin r → ℤ) (ha : S *ᵥ a = -a) :
    a ∈ torusDifferenceLattice S ↔
      ∃ t ∈ C.range, C (fun i => (-1 : ℂˣ) ^ a i) = conjugationCocycle σ t := by
  constructor
  · intro hm
    obtain ⟨k, hk⟩ := (mem_torusDifferenceLattice_iff S a).mp hm
    let b (i : Fin r) : ℂˣ := (-1 : ℂˣ) ^ (-k) i
    have hneg : bar (-1) = -1 := Units.ext (by change starRingEnd ℂ (-1) = -1; simp)
    have hc : σ (C b) = C (fun i => (-1 : ℂˣ) ^ ((S *ᵥ (-k)) i)) := by
      rw [hconj]
      exact congrArg C (funext (conj_monomial_of_real_unit S (-k) hneg))
    refine ⟨C b, ⟨b, rfl⟩, ?_⟩
    unfold conjugationCocycle
    rw [hc, ← map_inv, ← map_mul]
    apply congrArg C
    funext i
    change (-1 : ℂˣ) ^ a i = ((-1 : ℂˣ) ^ (-k i))⁻¹ * (-1 : ℂˣ) ^ ((S *ᵥ (-k)) i)
    rw [← zpow_neg, neg_neg, ← zpow_add, Matrix.mulVec_neg, hk]
    rfl
  · rintro ⟨_, ⟨v, rfl⟩, hv⟩
    by_contra hm
    let E := C.comp (complexTorusExp r)
    have hE (z : Fin r → ℂ) :
        σ (E (ofAdd z)) = E (ofAdd (complexTorusConjugation S z)) := by
      simp only [E, MonoidHom.comp_apply]
      rw [hconj, complexTorusExp_conjugation]
    obtain ⟨z, rfl⟩ := complexTorusExp_surjective r v
    refine not_coboundary_of_period (complexTorusPeriod r) (complexTorusPeriod_injective r)
      (complexTorusConjugation S) (complexTorusConjugation_involutive S hS) S.mulVecLin.toAddMonoidHom
      (complexTorusConjugation_period S) E σ hE ?_ a ha ?_ z.toAdd ?_
    · intro w hw
      apply (complexTorusExp_eq_one_iff w).mp
      exact hC (hw.trans (map_one C).symm)
    · exact fun k hk => hm ((mem_torusDifferenceLattice_iff S a).mpr ⟨k, hk⟩)
    · change C (complexTorusExp r (ofAdd ((1 / 2 : ℝ) • complexTorusPeriod r a))) =
        conjugationCocycle σ (C (complexTorusExp r z))
      rwa [complexTorusExp_half_period]

namespace ParabolicPair

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "M₀" => P.zeroLevi.identityComponent
local notation "B" => ℂ ⊗[ℝ] A
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)
local notation "jˣ" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom j))
local notation "c" => Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)
local notation "σ" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom c))

/-- An endomorphism of the Cartan is realized on full real points of the zero Levi
when it is the restriction of the adjoint action of an element of that Levi. -/
def IsRealizedZeroLeviCartanAction {h : LieSubalgebra ℝ (M₀).lieAlgebra}
    (w : h →ₗ[ℝ] h) : Prop :=
  ∃ g : P.zeroLeviSubgroup, ∀ X : h,
    R.ad (g : G) ((X : (M₀).lieAlgebra) : A) = ((w X : (M₀).lieAlgebra) : A)

/-- A complex representative with a specified half-coroot cocycle descends to full real
points of the zero Levi precisely when its anti-invariant coordinate lies in `1 - S`. -/
theorem isRealizedZeroLeviCartanAction_iff_mem_torusDifferenceLattice
    (hR : R.IsConnectedRealPoints) {h : LieSubalgebra ℝ (M₀).lieAlgebra} (w : h →ₗ[ℝ] h)
    (n : Bˣ) (hnL : n ∈ P.complexLeviHull)
    (hn : ∀ X : h, (n : B) * j ((X : (M₀).lieAlgebra) : A) * ↑n⁻¹ =
      j ((w X : (M₀).lieAlgebra) : A))
    {r : ℕ} (C : (Fin r → ℂˣ) →* Bˣ) (hC : Function.Injective C)
    (hcentralizer : C.range = P.complexLeviCartanCentralizer h)
    (S : Matrix (Fin r) (Fin r) ℤ) (hS : S * S = 1)
    (hconj : ∀ t : Fin r → ℂˣ, σ (C t) = C (fun i => ∏ k, bar (t k) ^ S i k))
    (a : Fin r → ℤ) (ha : S *ᵥ a = -a)
    (hcocycle : conjugationCocycle σ n = C (fun i => (-1 : ℂˣ) ^ a i)) :
    P.IsRealizedZeroLeviCartanAction w ↔ a ∈ torusDifferenceLattice S := by
  let Z (X : h) := j ((X : (M₀).lieAlgebra) : A)
  rw [mem_torusDifferenceLattice_iff_exists_coboundary C hC σ S hS hconj a ha]
  constructor
  · rintro ⟨g, hg⟩
    let u := jˣ (P.zeroLevi.toUnits g)
    have hu : σ u = u := by
      apply Units.ext
      change c (j (P.zeroLevi.toUnits g : A)) = j (P.zeroLevi.toUnits g : A)
      simp [Algebra.TensorProduct.includeRight_apply]
    let t := u⁻¹ * n
    refine ⟨t, ?_, ?_⟩
    · rw [hcentralizer]
      refine ⟨P.complexLeviHull.mul_mem (P.complexLeviHull.inv_mem
        (P.zeroLevi_toUnits_mem_complexLeviHull hR g)) hnL, fun X => ?_⟩
      have huX : (u : B) * Z X * ↑u⁻¹ = (n : B) * Z X * ↑n⁻¹ := by
        rw [show (n : B) * Z X * ↑n⁻¹ = _ from hn X]
        have he := congrArg (j : A → B) (hg X)
        rw [R.ad_apply, map_mul, map_mul] at he
        change (jˣ (R.toUnits (g : G)) : B) * Z X * (jˣ (R.toUnits (g : G))⁻¹ : B) = _ at he
        simpa only [u, ← map_inv, P.zeroLevi_toUnits_apply] using he
      change (↑u⁻¹ : B) * (n : B) * Z X = Z X * ((↑u⁻¹ : B) * (n : B))
      calc
        _ = ↑u⁻¹ * ((n : B) * Z X * ↑n⁻¹ * n) := by
          simp only [mul_assoc, Units.inv_mul, mul_one]
        _ = ↑u⁻¹ * ((u : B) * Z X * ↑u⁻¹ * n) := by rw [← huX]
        _ = _ := by
          simp only [mul_assoc, ← mul_assoc (↑u⁻¹ : B) (u : B), Units.inv_mul, one_mul]
    · rw [← hcocycle]
      change n⁻¹ * σ n = (u⁻¹ * n)⁻¹ * σ (u⁻¹ * n)
      rw [mul_inv_rev, map_mul, map_inv, hu]
      simp [mul_assoc]
  · rintro ⟨t, htC, ht⟩
    obtain ⟨htL, htZ⟩ := hcentralizer ▸ htC
    let u := n * t⁻¹
    obtain ⟨huL, huZ, huC⟩ := adjust_conjugationCocycle_in_subgroup σ P.complexLeviHull Z
      hnL htL (fun X => (htZ X : _ = _)) (Commute.one_right t)
      (by rw [one_mul, hcocycle, ht])
    have hu : σ u = u := mul_left_cancel (a := u⁻¹)
      (huC.trans (inv_mul_cancel u).symm)
    let u₀ := realUnitOfConjugationFixed u hu
    have hu₀ : jˣ u₀ = u := includeRight_realUnitOfConjugationFixed u hu
    have hu₀mem : u₀ ∈ P.leviHull := (P.includeRight_mem_complexLeviHull_iff hR u₀).mp (hu₀ ▸ huL)
    have hL := (P.leviGroup_isConnectedRealPoints_of_connectedRealPoints hR).1
    obtain ⟨z, hz⟩ : u₀ ∈ P.leviGroup.toUnits.range := hL ▸ hu₀mem
    have had (X : h) : R.ad (z : G) ((X : (M₀).lieAlgebra) : A) =
        ((w X : (M₀).lieAlgebra) : A) := by
      apply includeRight_injective
      rw [R.ad_apply, map_mul, map_mul]
      change (jˣ (P.leviGroup.toUnits z) : B) * Z X *
        (jˣ (P.leviGroup.toUnits z)⁻¹ : B) = _
      rw [hz, map_inv, hu₀]
      exact (huZ X).trans (hn X)
    refine ⟨P.zeroLeviPart z, fun X => ?_⟩
    rw [← splitPartExp_ad_cartan P (P.splitCoord z) X, ← R.ad_mul, P.zeroLeviPart_mul_splitPartExp]
    exact had X

end ParabolicPair

end Langlands.RealReductive
