import Langlands.Representation.RealReductive.ParabolicLeviCartanCorootCoordinates
import Langlands.Representation.RealReductive.ParabolicLanglands

/-! # Real descent of a Cartan reflection representative -/

noncomputable section

set_option autoImplicit false

open scoped Matrix TensorProduct
open Langlands.LinearLieGroup Multiplicative NormedSpace

namespace Langlands.RealReductive

open private complexCoordinate_real includeRight_injective complexCoordinate_conj
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]

local notation "B" => ℂ ⊗[ℝ] A
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)
local notation "jˣ" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom j))
local notation "c" => Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)
local notation "σ" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom c))
local notation "bar" => Units.map Complex.conjAe.toAlgHom.toMonoidHom

private theorem exists_includeRight_eq_of_conj_eq {x : B} (hx : c x = x) :
    ∃ a : A, j a = x := by
  let realCoordinates := (Module.finBasis ℝ A).equivFun
  let complexCoordinates := (Module.Basis.baseChange ℂ (Module.finBasis ℝ A)).equivFun
  let a := realCoordinates.symm fun i => (complexCoordinates x i).re
  refine ⟨a, complexCoordinates.injective ?_⟩
  funext i
  change complexCoordinates (j a) i = complexCoordinates x i
  rw [complexCoordinate_real]
  change (↑(realCoordinates a i) : ℂ) = complexCoordinates x i
  rw [LinearEquiv.apply_symm_apply]
  have hi := complexCoordinate_conj x i
  change complexCoordinates (c x) i = star (complexCoordinates x i) at hi
  rw [hx] at hi
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hi
    change (complexCoordinates x i).im = -(complexCoordinates x i).im at him
    change 0 = (complexCoordinates x i).im
    linarith

private theorem exists_includeRight_unit_eq_of_conj_eq {u : Bˣ} (hu : σ u = u) :
    ∃ a : Aˣ, jˣ a = u := by
  obtain ⟨a, ha⟩ := exists_includeRight_eq_of_conj_eq (congrArg Units.val hu)
  have hinv : σ (u⁻¹) = u⁻¹ := by rw [map_inv, hu]
  obtain ⟨b, hb⟩ := exists_includeRight_eq_of_conj_eq (congrArg Units.val hinv)
  have hab : a * b = 1 := by
    apply includeRight_injective
    rw [map_mul, map_one, ha, hb, Units.mul_inv]
  have hba : b * a = 1 := by
    apply includeRight_injective
    rw [map_mul, map_one, ha, hb, Units.inv_mul]
  exact ⟨⟨a, b, hab, hba⟩, Units.ext ha⟩

/-- Descend a unit fixed by coefficient conjugation to the real algebra. -/
def realUnitOfConjugationFixed (u : Bˣ) (hu : σ u = u) : Aˣ :=
  (exists_includeRight_unit_eq_of_conj_eq hu).choose

theorem includeRight_realUnitOfConjugationFixed (u : Bˣ) (hu : σ u = u) :
    jˣ (realUnitOfConjugationFixed u hu) = u :=
  (exists_includeRight_unit_eq_of_conj_eq hu).choose_spec

private theorem conj_monomial_of_real_unit {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ)
    (a : Fin r → ℤ) {x : ℂˣ} (hx : bar x = x) (i : Fin r) :
    (∏ k, bar (x ^ a k) ^ S i k) = x ^ ((S *ᵥ a) i) := by
  simp only [map_zpow, hx, ← zpow_mul, Matrix.mulVec_apply_eq_sum, mul_comm (a _) (S _ _)]
  change (∏ k, zpowersHom ℂˣ x (ofAdd (S i k * a k))) =
    zpowersHom ℂˣ x (ofAdd (∑ k, S i k * a k))
  rw [ofAdd_sum, map_prod]

private theorem mulVec_eq_neg_of_zpow {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    {a : Fin r → ℤ} (x : ℂˣ) (hx : 1 < ‖(x : ℂ)‖)
    (h : ∀ i, x ^ ((S *ᵥ a) i) = (x ^ a i)⁻¹) : S *ᵥ a = -a := by
  funext i
  have hi := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (h i)
  rw [← zpow_neg] at hi
  simp only [Units.val_zpow_eq_zpow_val, Complex.norm_zpow] at hi
  exact (zpow_right_strictMono₀ hx).injective hi

namespace ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "M₀" => P.zeroLevi.identityComponent

private theorem splitPartExp_ad_cartan
    {h : LieSubalgebra ℝ (M₀).lieAlgebra} (H : P.splitPart) (X : h) :
    R.ad (P.splitPartExp H : G) ((X : (M₀).lieAlgebra) : A) =
      ((X : (M₀).lieAlgebra) : A) := by
  have hX : ((X : (M₀).lieAlgebra) : A) ∈ P.zeroLevi.lieAlgebra :=
    P.zeroLevi.identityComponent_lieAlgebra ▸ (X : (M₀).lieAlgebra).property
  have hcomm : Commute (H : A) ((X : (M₀).lieAlgebra) : A) :=
    (((P.mem_zeroLeviLieAlgebra _).mp (P.mem_zeroLevi_lieAlgebra.mp hX).2 H H.2).1).symm
  rw [P.coe_splitPartExp, R.ad_apply]
  have hexp : Commute ((R.toUnits (R.exp ⟨H, P.splitPart_le H.2⟩) : Aˣ) : A)
      ((X : (M₀).lieAlgebra) : A) := by
    rw [R.coe_toUnits_exp]
    exact hcomm.exp_left
  rw [hexp.eq, mul_assoc, Units.mul_inv, mul_one]

/-- For a normalized noncompact imaginary root plane of a compact Cartan in the
zero Levi, nonrealization of the reflection gives the lattice obstruction. -/
theorem hasReflectionLatticeObstruction_of_not_isRealizedReflection
    {h : LieSubalgebra ℝ (M₀).lieAlgebra} {α : h →ₗ[ℝ] ℂ}
    {T : h} {U V : (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hCartan : (M₀).IsCompactCartan h)
    (hUV : (M₀).IsNoncompactCartanRootPlane α U V) (hT : (α T).im = 1)
    (hBracket : ⁅U, V⁆ = (T : (M₀).lieAlgebra))
    (hreal : ¬ (M₀).IsRealizedReflection P.zeroLevi h α) :
    (M₀).HasReflectionLatticeObstruction P.zeroLevi h α := by
  obtain ⟨r, C, hC, hcentralizer, S, a, hS, hconj, hcoroot⟩ :=
    P.exists_complexLeviCartanCorootCoordinates hR hCartan hUV hT hBracket
  let x : ℂˣ := Units.mk0 2 (by norm_num)
  have hx : bar x = x := Units.ext (map_ofNat (starRingEnd ℂ) 2)
  have ha : S *ᵥ a = -a := by
    have he := (M₀).noncompactCorootCocharacter_conj hCartan.1 hUV hT hBracket x
    rw [hx, hcoroot x, hconj, ← map_inv C] at he
    apply mulVec_eq_neg_of_zpow x (by
      change 1 < ‖(2 : ℂ)‖
      norm_num)
    intro i
    exact (conj_monomial_of_real_unit S a hx i).symm.trans (congrFun (hC he) i)
  let n := (M₀).noncompactRootRotation U Real.pi
  have hn := (P.noncompactRootRotationInComplexLeviHull U Real.pi).property
  have hreflection := (M₀).normalizedNoncompactCartanRootPlane_halfTurn_reflection hUV hT hBracket
  have hcocycle : n⁻¹ * σ n = C (fun i => (-1) ^ a i) :=
    ((M₀).normalizedNoncompactCartanRootPlane_cocycle_eq_coroot_neg_one
      hCartan.1 hUV hT hBracket).trans (hcoroot (-1))
  apply (M₀).hasReflectionLatticeObstruction_of_torusCoordinates P.zeroLevi h α
    P.complexLeviHull n hn (P.zeroLevi_toUnits_mem_complexLeviHull hR)
    hreflection C hC (fun t => by rw [hcentralizer]; rfl) S hS hconj a ha ?_ hcocycle
  intro k hk
  let t := C (fun i => (-1) ^ k i)
  have ht : t ∈ P.complexLeviCartanCentralizer h :=
    hcentralizer ▸ ⟨_, rfl⟩
  have hneg : bar (-1) = -1 := by
    apply Units.ext
    change starRingEnd ℂ (-1) = -1
    simp
  have hσt : σ t = C (fun i => (-1) ^ ((S *ᵥ k) i)) := by
    rw [hconj]
    exact congrArg C (funext (conj_monomial_of_real_unit S k hneg))
  have hk' : a + S *ᵥ k = k := by rw [hk, sub_add_cancel]
  let u := n * t
  have hσn : σ n = n * C (fun i => (-1) ^ a i) := by
    rw [← hcocycle, mul_inv_cancel_left]
  have hu : σ u = u := by
    change σ (n * t) = n * t
    rw [map_mul, hσn, mul_assoc, hσt, ← map_mul]
    apply congrArg (fun w : Fin r → ℂˣ => n * C w)
    funext i
    change (-1 : ℂˣ) ^ a i * (-1) ^ ((S *ᵥ k) i) = (-1) ^ k i
    rw [← zpow_add]
    exact congrArg (fun z : Fin r → ℤ => (-1 : ℂˣ) ^ z i) hk'
  let u₀ := realUnitOfConjugationFixed u hu
  have hu₀ : jˣ u₀ = u := includeRight_realUnitOfConjugationFixed u hu
  have hu₀mem : u₀ ∈ P.leviHull := (P.includeRight_mem_complexLeviHull_iff hR u₀).mp
    (hu₀ ▸ P.complexLeviHull.mul_mem hn ht.1)
  have hL := (P.leviGroup_isConnectedRealPoints_of_connectedRealPoints hR).1
  obtain ⟨z, hz⟩ : u₀ ∈ P.leviGroup.toUnits.range := hL ▸ hu₀mem
  have had (X : h) : R.ad (z : G) ((X : (M₀).lieAlgebra) : A) =
      ((M₀).rootReflection h α X : (M₀).lieAlgebra) := by
    apply includeRight_injective
    rw [R.ad_apply, map_mul, map_mul]
    change (jˣ (P.leviGroup.toUnits z) : B) * j ((X : (M₀).lieAlgebra) : A) *
      (jˣ (P.leviGroup.toUnits z)⁻¹ : B) = _
    rw [hz, map_inv, hu₀]
    simp only [u, Units.val_mul, mul_inv_rev]
    rw [mul_assoc (n : B) (t : B), (ht.2 X).eq,
      mul_assoc (n : B), mul_assoc _ (t : B), ← mul_assoc (t : B), Units.mul_inv, one_mul]
    simpa only [mul_assoc] using hreflection X
  apply hreal
  refine ⟨P.zeroLeviPart z, fun X => ?_⟩
  rw [P.zeroLevi_toUnits_apply, ← R.ad_apply, ← P.splitPartExp_ad_cartan (P.splitCoord z) X,
    ← R.ad_mul, P.zeroLeviPart_mul_splitPartExp]
  exact had X

end ParabolicPair

end Langlands.RealReductive
