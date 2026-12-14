import Langlands.Shimura.Unitary.KottwitzSimilitudeProduct
import Langlands.Shimura.Unitary.KottwitzRegularStableConjugacyComparisonProof
import Langlands.Shimura.Unitary.InvolutionBaseChangeTower
import Langlands.Algebra.UnitConjugacyDescent

/-! # Ambient conjugacy and common multipliers in the regular fibres -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open NumberField Langlands.BaseChange.Unitary Langlands.Global
open scoped TensorProduct

namespace Langlands.Shimura.KottwitzLocal
open KottwitzUnramified

namespace SimilitudeProduct

universe z w
variable {k A I : Type*} [CommRing k] [Ring A] [Algebra k A] {n : ℕ}
  {S : I → Type*} [∀ i, CommRing (S i)] [∀ i, TopologicalSpace (S i)]
  {σ : AlgebraInvolution k A} {C : ∀ i, SimilitudeModel.{z,w} (S i) n}
  (P : SimilitudeProduct σ C)

theorem components_stable_iff (hs : Function.Injective P.diagonal) (x y : σ.similitudes) :
    (∀ i, (C i).IsStablyConjugate (P.components x i) (P.components y i)) ↔
      x.val.2 = y.val.2 ∧ IsConj x.val.1 y.val.1 := by
  constructor
  · intro h
    refine ⟨hs (funext fun i => (h i).1), ?_⟩
    choose g hg using fun i => (h i).2
    obtain ⟨a,rfl⟩ := P.onUnits.surjective g
    apply isConj_iff.mpr
    refine ⟨a, P.onUnits.injective ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact funext hg
  · rintro ⟨hm,hc⟩ i
    obtain ⟨a,ha⟩ := isConj_iff.mp hc
    refine ⟨congrFun (congrArg P.diagonal hm) i, P.onUnits a i, ?_⟩
    have he := congrArg P.onUnits ha
    rw [map_mul, map_mul, map_inv] at he
    exact congrFun he i

end SimilitudeProduct

section Descent
open AlgebraInvolution
variable {A : Type*} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
  {k L : Type*} [Field k] [Field L] [Algebra ℚ k] [Algebra ℚ L]

/-- Forget the multiplier on the named point group. -/
def ambientUnit (k : Type*) [Field k] [Algebra ℚ k] : σ.Points k →* (k ⊗[ℚ] A)ˣ :=
  (σ.baseChange k).underlyingUnit

theorem descent_of_conjugacy [Infinite k] [Module.Finite ℚ A] (e : k →ₐ[ℚ] L)
    (x y : σ.Points k) (h : IsConj (σ.pointsMap e x) (σ.pointsMap e y)) :
    x.val.2 = y.val.2 ∧ IsConj x.val.1 y.val.1 := by
  have hm := (Points.multiplier σ L).map_isConj h
  rw [isConj_iff_eq, pointsMap_multiplier, pointsMap_multiplier] at hm
  refine ⟨Units.map_injective e.injective hm, ?_⟩
  let : Algebra k L := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ k L := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  let t := baseChangeTowerEquiv ℚ k L A
  let i : (k ⊗[ℚ] A)ˣ →* (L ⊗[k] (k ⊗[ℚ] A))ˣ :=
    Units.map Algebra.TensorProduct.includeRight.toMonoidHom
  let π := (Units.map t.toMonoidHom).comp (ambientUnit σ L)
  have hπ (z : σ.Points k) : π (σ.pointsMap e z) = i z.val.1 := by
    apply Units.ext
    let a : k ⊗[ℚ] A := z.val.1.val
    change t (changeCoefficients e a) = (1 ⊗ₜ[k] a)
    clear_value a
    induction a using TensorProduct.inductionOn with
    | tmul r a =>
      rw [changeCoefficients_tmul, baseChangeTowerEquiv_tmul]
      change (algebraMap k L r) ⊗ₜ[k] ((1 : k) ⊗ₜ[ℚ] a) = _
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.smul_tmul']
      change (1 : L) ⊗ₜ[k] ((r * 1) ⊗ₜ[ℚ] a) = _
      rw [mul_one]
    | add a b ha hb => simp only [map_add, ha, hb, TensorProduct.tmul_add]
  have hc := π.map_isConj h
  rw [hπ,hπ] at hc
  exact isConj_of_isConj_tensorProduct (k := k) (L := L) (A := k ⊗[ℚ] A) hc

end Descent

section Geometric
variable {E K A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A] {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
  (C : GeometricChart c θ) {k : Type*} [Field k] [Algebra ℚ k] [Infinite k]

local notation "τ" => σ.rationalInvolution

theorem geometric_conjugacy_iff (e : k →ₐ[ℚ] PadicAlgCl p) (x y : (τ).Points k)
    (hx : ∀ i, (pointMatrices C (AlgHom.id ℚ _) ((τ).pointsMap e x) i).charpoly.Separable) :
    (∃ g : GeometricPoints σ p, g⁻¹ * (τ).pointsMap e y * g = (τ).pointsMap e x) ↔
      x.val.2 = y.val.2 ∧ IsConj x.val.1 y.val.1 := by
  constructor
  · rintro ⟨g,hg⟩
    apply descent_of_conjugacy (τ) e x y
    exact (isConj_iff.mpr ⟨g⁻¹, by rw [inv_inv]; exact hg⟩).symm
  rintro ⟨hm,hc⟩
  refine geometric_conjugator_of_charpoly C _ _ (congrArg (Units.map e.toMonoidHom) hm) hx ?_
  intro j
  let f := (Pi.evalRingHom _ j).comp (C.coordinates.toRingHom.comp
    (AlgebraInvolution.changeCoefficients (A := A) e).toRingHom)
  obtain ⟨v,hv⟩ := isConj_iff.mp ((Units.map f.toMonoidHom).map_isConj hc)
  simp only [pointMatrices, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply]
  change (Units.map f.toMonoidHom x.val.1).val.charpoly =
    (Units.map f.toMonoidHom y.val.1).val.charpoly
  rw [← hv, Units.val_mul, Units.val_mul]
  simp [Matrix.coe_units_inv]

end Geometric
end Langlands.Shimura.KottwitzLocal
