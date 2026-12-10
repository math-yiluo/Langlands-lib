import Langlands.Shimura.PEL.HarrisKottwitzRegularCentralizerMeasures
import Langlands.Shimura.Unitary.KottwitzSplitChartCoordinates
import Langlands.Shimura.Unitary.InvolutionBaseChangeTower
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Descent of the regular norm centralizer algebra -/

noncomputable section

open NumberField Topology
open Langlands.BaseChange Langlands.Global Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzDual
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzGlobal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}

local notation "σ" => D.rationalInvolution
local notation "B" γ:max => (σ).similitudeCentralizerAlgebra γ
local notation "τ" γ:max => (σ).similitudeCentralizerInvolution γ
local notation "j[" γ ", " S "]" => (σ).similitudeCentralizerInclusion γ S

section Conjugation

variable {R : Type} [CommRing R] [Algebra ℚ R]

private def pointConjugation (g : (σ).Points R) : (R ⊗[ℚ] A) ≃ₐ[R] (R ⊗[ℚ] A) :=
  MulSemiringAction.toAlgEquiv R _
    (ConjAct.toConjAct (((σ).baseChange R).underlyingUnit g))

omit [NumberField K] [IsTotallyComplex K] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem commute_tensorScalar (k : K) (z : R ⊗[ℚ] A) :
    Commute z ((1 : R) ⊗ₜ[ℚ] algebraMap K A k) := by
  induction z using TensorProduct.inductionOn with
  | tmul r a =>
      change (r ⊗ₜ[ℚ] a) * (1 ⊗ₜ[ℚ] algebraMap K A k) =
        (1 ⊗ₜ[ℚ] algebraMap K A k) * (r ⊗ₜ[ℚ] a)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.commutes k a]
  | add z₁ z₂ h₁ h₂ => exact h₁.add_left h₂

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem pointConjugation_tensorScalar (g : (σ).Points R) (k : K) :
    pointConjugation (D := D) g ((1 : R) ⊗ₜ[ℚ] algebraMap K A k) =
      (1 : R) ⊗ₜ[ℚ] algebraMap K A k := by
  let u := ((σ).baseChange R).underlyingUnit g
  let a : R ⊗[ℚ] A := (1 : R) ⊗ₜ[ℚ] algebraMap K A k
  change u.val * a * (u⁻¹ : (R ⊗[ℚ] A)ˣ).val = a
  rw [(commute_tensorScalar k u.val).eq, mul_assoc, Units.mul_inv, mul_one]

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem pointConjugation_unit (g x : (σ).Points R) :
    pointConjugation (D := D) g (x.1.1 : R ⊗[ℚ] A) = ((g * x * g⁻¹).1.1 : R ⊗[ℚ] A) := rfl

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem pointConjugation_involution (g : (σ).Points R) (z : R ⊗[ℚ] A) :
    pointConjugation (D := D) g ((σ).baseChange R z) =
      (σ).baseChange R (pointConjugation (D := D) g z) := by
  let ρ := (σ).baseChange R
  let u := ρ.underlyingUnit g
  let m := scalarUnits (A := R ⊗[ℚ] A) (ρ.multiplier g)
  have hg : u * ρ.units u = m := (ρ.mem_similitudes_iff_units g.val).mp g.property
  have hu : ρ.units u = u⁻¹ * m := by rw [← hg, inv_mul_cancel_left]
  have hu' : (ρ.units u)⁻¹ = m⁻¹ * u := by rw [hu, mul_inv_rev, inv_inv]
  let z' := u.val * ρ z * (u⁻¹ : (R ⊗[ℚ] A)ˣ).val
  have hm : Commute m.val z' := Algebra.commutes _ _
  change z' = ρ (u.val * z * (u⁻¹ : (R ⊗[ℚ] A)ˣ).val)
  rw [ρ.apply_mul, ρ.apply_mul, ← ρ.units_val u, ← ρ.units_val u⁻¹, ρ.units_inv, hu', hu]
  symm
  calc
    _ = (m⁻¹ : (R ⊗[ℚ] A)ˣ).val * (z' * m.val) := by
      simp only [z', Units.val_mul, mul_assoc]
    _ = z' := by rw [← hm.eq, ← mul_assoc, Units.inv_mul, one_mul]

end Conjugation

section ScalarExtension

open Algebra.TensorProduct AlgebraInvolution

variable {R S : Type} [Field R] [Field S] [Algebra ℚ R] [Algebra ℚ S]

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
/-- Geometric conjugation from a regular rational entry identifies its scalar-extended
centralizer algebra with an algebra over the coefficient field of the matched point.
If a semilinear conjugation fixes the matched point, it acts on this algebra through
its action on the coefficients. -/
private theorem exists_regularCentralizerNormMap {γ : (σ).similitudes}
    {y : (σ).Points R} {g : (σ).Points S}
    (hdiv : D.IsDivision) (hreg : IsRegularRational D γ)
    (e : R →ₐ[ℚ] S)
    (hg : g * (σ).diagonalPoints S γ * g⁻¹ = (σ).pointsMap e y)
    (φ : R →ₐ[ℚ] R) (δ : (σ).Points R)
    (hy : δ * (σ).pointsMap φ y * δ⁻¹ = y) :
    ∃ F : R ⊗[ℚ] B γ →ₐ[R] R ⊗[ℚ] A,
      (∀ z, changeCoefficients e (F z) =
        pointConjugation (D := D) g (j[γ, S] (changeCoefficients e z))) ∧
      (∀ z, pointConjugation (D := D) δ (changeCoefficients φ (F z)) =
        F (changeCoefficients φ z)) := by
  classical
  let := D.divisionRingOfIsDivision hdiv
  let := D.finite
  let := D.central
  let a := (σ).underlyingUnit γ
  let v : R ⊗[ℚ] A := y.1.1
  let b := Module.finBasis ℚ (B γ)
  let bR := b.baseChange R
  have hr (i : Fin (Module.finrank ℚ (B γ))) :
      ∃ c : Fin (Langlands.CentralSimple.reducedDegree K A) → K,
        (b i : A) = ∑ k, c k • (a : A) ^ (k : ℕ) :=
    Langlands.JacquetLanglands.exists_sum_pow_of_commute_regular_division K A hreg
      (((σ).mem_similitudeCentralizerAlgebra_iff γ (b i : A)).mp (b i).property).symm
  choose c hc using hr
  let d (i : Fin (Module.finrank ℚ (B γ))) : R ⊗[ℚ] A :=
    ∑ k, ((1 : R) ⊗ₜ[ℚ] algebraMap K A (c i k)) * v ^ (k : ℕ)
  let f := bR.constr R d
  have hv : pointConjugation (D := D) g ((1 : S) ⊗ₜ[ℚ] (a : A)) = changeCoefficients e v := by
    change pointConjugation (D := D) g (((σ).diagonalPoints S γ).1.1 : S ⊗[ℚ] A) = _
    rw [pointConjugation_unit, hg]
    rfl
  have hd (i : Fin (Module.finrank ℚ (B γ))) :
      changeCoefficients e (d i) = pointConjugation (D := D) g ((1 : S) ⊗ₜ[ℚ] (b i : A)) := by
    have hb : (1 : S) ⊗ₜ[ℚ] (b i : A) =
        ∑ k, ((1 : S) ⊗ₜ[ℚ] algebraMap K A (c i k)) *
          (((1 : S) ⊗ₜ[ℚ] (a : A)) ^ (k : ℕ)) := by
      conv_lhs => rw [hc i, TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Algebra.smul_def]
      change (includeRight : A →ₐ[ℚ] S ⊗[ℚ] A)
        (algebraMap K A (c i k) * (a : A) ^ (k : ℕ)) = _
      rw [_root_.map_mul, map_pow]
      rfl
    rw [hb]
    simp only [d, map_sum, _root_.map_mul, map_pow, hv, pointConjugation_tensorScalar,
      changeCoefficients_tmul, _root_.map_one]
  have hscalar {B₀ : Type} [Ring B₀] [Algebra ℚ B₀] (r : R) :
      changeCoefficients e (algebraMap R (R ⊗[ℚ] B₀) r) =
        algebraMap S (S ⊗[ℚ] B₀) (e r) :=
    changeCoefficients_tmul e r 1
  have hf (z : R ⊗[ℚ] B γ) :
      changeCoefficients e (f z) = pointConjugation (D := D) g (j[γ, S] (changeCoefficients e z)) := by
    rw [← bR.sum_repr z]
    simp only [map_sum, map_smul, f, Module.Basis.constr_basis]
    apply Finset.sum_congr rfl
    intro i _
    let r := bR.repr z i
    change changeCoefficients e (r • d i) =
      pointConjugation (D := D) g (j[γ, S] (changeCoefficients e (r • bR i)))
    rw [Algebra.smul_def r (d i), Algebra.smul_def r (bR i)]
    rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_mul, hd]
    have hi : j[γ, S] (changeCoefficients e (bR i)) = (1 : S) ⊗ₜ[ℚ] (b i : A) := by
      rw [show bR i = (1 : R) ⊗ₜ[ℚ] b i from Module.Basis.baseChange_apply R b i]
      simp only [changeCoefficients_tmul, _root_.map_one, similitudeCentralizerInclusion_tmul]
    rw [hi, hscalar, hscalar, (j[γ, S]).commutes, (pointConjugation (D := D) g).commutes]
  have he := changeCoefficients_injective (A := A) e.injective
  have h₁ : f 1 = 1 := he (by simp only [hf, _root_.map_one])
  have hm (x z : R ⊗[ℚ] B γ) : f (x * z) = f x * f z :=
    he (by simp only [hf, _root_.map_mul])
  let F : R ⊗[ℚ] B γ →ₐ[R] R ⊗[ℚ] A :=
    { f with
      map_zero' := f.map_zero
      map_one' := h₁
      map_mul' := hm
      commutes' := fun r => he (show changeCoefficients e (f (algebraMap R _ r)) = _ by
        rw [hf, hscalar, hscalar, (j[γ, S]).commutes, (pointConjugation (D := D) g).commutes]) }
  refine ⟨F, hf, ?_⟩
  have hv' : pointConjugation (D := D) δ (changeCoefficients φ v) = v := by
    change pointConjugation (D := D) δ (((σ).pointsMap φ y).1.1 : R ⊗[ℚ] A) = _
    rw [pointConjugation_unit, hy]
  have hd' (i : Fin (Module.finrank ℚ (B γ))) :
      pointConjugation (D := D) δ (changeCoefficients φ (d i)) = d i := by
    simp only [d, map_sum, _root_.map_mul, map_pow, changeCoefficients_tmul,
      _root_.map_one, pointConjugation_tensorScalar, hv']
  intro z
  rw [← bR.sum_repr z]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let r := bR.repr z i
  change pointConjugation (D := D) δ (changeCoefficients φ (F (r • bR i))) =
    F (changeCoefficients φ (r • bR i))
  have hφ {B₀ : Type} [Ring B₀] [Algebra ℚ B₀] :
      changeCoefficients φ (algebraMap R (R ⊗[ℚ] B₀) r) =
        algebraMap R (R ⊗[ℚ] B₀) (φ r) :=
    changeCoefficients_tmul φ r 1
  have hi : changeCoefficients φ (bR i) = bR i := by
    rw [show bR i = (1 : R) ⊗ₜ[ℚ] b i from Module.Basis.baseChange_apply R b i]
    simp only [changeCoefficients_tmul, _root_.map_one]
  have hFi : F (bR i) = d i := Module.Basis.constr_basis bR R d i
  simp only [Algebra.smul_def r (bR i), _root_.map_mul, F.commutes, hφ, hi, hFi, hd',
    (pointConjugation (D := D) δ).commutes]

private theorem towerEquiv_symm_tmul_changeCoefficients {V : Type} [Ring V] [Algebra ℚ V]
    (e : R →ₐ[ℚ] S) (s : S) (z : R ⊗[ℚ] V) :
    letI := e.toAlgebra
    letI : IsScalarTower ℚ R S := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
    (baseChangeTowerEquiv ℚ R S V).symm (s ⊗ₜ[R] z) = s • changeCoefficients e z := by
  let := e.toAlgebra
  let : IsScalarTower ℚ R S := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  induction z using TensorProduct.inductionOn with
  | tmul r a =>
      rw [baseChangeTowerEquiv_symm_tmul, changeCoefficients_tmul, TensorProduct.smul_tmul']
      change (e r * s) ⊗ₜ[ℚ] a = (s * e r) ⊗ₜ[ℚ] a
      rw [mul_comm]
  | add z₁ z₂ h₁ h₂ =>
      simp only [TensorProduct.tmul_add, _root_.map_add, h₁, h₂, smul_add]

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem regularCentralizerNormMap_range {γ : (σ).similitudes}
    {y : (σ).Points R} {g : (σ).Points S}
    (e : R →ₐ[ℚ] S)
    (hg : g * (σ).diagonalPoints S γ * g⁻¹ = (σ).pointsMap e y)
    (F : R ⊗[ℚ] B γ →ₐ[R] R ⊗[ℚ] A)
    (hF : ∀ z, changeCoefficients e (F z) =
      pointConjugation (D := D) g (j[γ, S] (changeCoefficients e z))) :
    Function.Injective F ∧ F.range = Subalgebra.centralizer R {(y.1.1 : R ⊗[ℚ] A)} := by
  let := e.toAlgebra
  let : IsScalarTower ℚ R S := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  let a : A := (σ).underlyingUnit γ
  let v : R ⊗[ℚ] A := y.1.1
  let c := pointConjugation (D := D) g
  let Z := Subalgebra.centralizer R {v}
  have hcv : c ((1 : S) ⊗ₜ[ℚ] a) = changeCoefficients e v := by
    change c (((σ).diagonalPoints S γ).1.1 : S ⊗[ℚ] A) = _
    rw [show c = pointConjugation (D := D) g from rfl, pointConjugation_unit, hg]
    rfl
  have hI : Function.Injective F := by
    intro x z hxz
    apply changeCoefficients_injective e.injective
    apply (σ).similitudeCentralizerInclusion_injective γ S
    apply c.injective
    rw [← hF, ← hF, hxz]
  have hZ (x : R ⊗[ℚ] B γ) : F x ∈ Z := by
    have hmem : j[γ, S] (changeCoefficients e x) ∈
        Subalgebra.centralizer S {((1 : S) ⊗ₜ[ℚ] a)} :=
      (Langlands.CentralSimple.baseChangeElementCentralizer S a (changeCoefficients e x)).property
    have hc : Commute ((1 : S) ⊗ₜ[ℚ] a) (j[γ, S] (changeCoefficients e x)) := by
      show ((1 : S) ⊗ₜ[ℚ] a) * j[γ, S] (changeCoefficients e x) =
        j[γ, S] (changeCoefficients e x) * ((1 : S) ⊗ₜ[ℚ] a)
      simpa only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] using hmem
    have h := hc.map c
    rw [hcv, ← hF] at h
    have hx : Commute v (F x) := changeCoefficients_injective e.injective (by
      simpa only [_root_.map_mul] using h.eq)
    simpa only [Z, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] using hx.eq
  let F₀ := F.codRestrict Z hZ
  let J := Langlands.CentralSimple.baseChangeElementCentralizer (F := R) S v
  let cA := (baseChangeTowerEquiv ℚ R S A).symm
  let cB := (baseChangeTowerEquiv ℚ R S (B γ)).symm
  let F₁ := F₀.toLinearMap.lTensor S
  have hF₁ (x : S ⊗[R] (R ⊗[ℚ] B γ)) :
      cA (J (F₁ x)).val = c (j[γ, S] (cB x)) := by
    induction x using TensorProduct.inductionOn with
    | tmul s z =>
        change cA ((J (s ⊗ₜ[R] F₀ z)).val) = c (j[γ, S] (cB (s ⊗ₜ[R] z)))
        change cA (s ⊗ₜ[R] F z) = c (j[γ, S] (cB (s ⊗ₜ[R] z)))
        simp only [c, cA, cB, towerEquiv_symm_tmul_changeCoefficients e, map_smul, hF]
    | add x z hx hz =>
        simp only [_root_.map_add, Subalgebra.coe_add, hx, hz]
  have hsur : Function.Surjective F₀ := by
    change Function.Surjective F₀.toLinearMap
    apply (Module.FaithfullyFlat.lTensor_surjective_iff_surjective R S F₀.toLinearMap).mp
    intro u
    let z := cA (J u).val
    have hcomm : Commute ((1 : S) ⊗ₜ[R] v) (J u).val := by
      show ((1 : S) ⊗ₜ[R] v) * (J u).val = (J u).val * ((1 : S) ⊗ₜ[R] v)
      simpa only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] using (J u).property
    have hleft : cA ((1 : S) ⊗ₜ[R] v) = c ((1 : S) ⊗ₜ[ℚ] a) := by
      rw [hcv]
      simpa only [cA, one_smul] using towerEquiv_symm_tmul_changeCoefficients e (1 : S) v
    have hcz : Commute ((1 : S) ⊗ₜ[ℚ] a) (c.symm z) := by
      have h := hcomm.map (c.symm.comp cA.toAlgHom)
      change Commute (c.symm (cA ((1 : S) ⊗ₜ[R] v))) (c.symm z) at h
      rwa [hleft, c.symm_apply_apply] at h
    have hz : c.symm z ∈ Subalgebra.centralizer S {((1 : S) ⊗ₜ[ℚ] a)} := by
      simpa only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] using hcz.eq
    let J₀ := Langlands.CentralSimple.baseChangeElementCentralizer (F := ℚ) S a
    let w := J₀.symm ⟨_, hz⟩
    have hw : j[γ, S] w = c.symm z := congrArg Subtype.val (J₀.apply_symm_apply ⟨_, hz⟩)
    refine ⟨cB.symm w, J.injective (Subtype.ext (cA.injective ?_))⟩
    change cA (J (F₁ (cB.symm w))).val = z
    rw [hF₁, cB.apply_symm_apply, hw, c.apply_symm_apply]
  refine ⟨hI, le_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨x, rfl⟩ := hz
    exact hZ x
  · intro z hz
    obtain ⟨x, hx⟩ := hsur ⟨z, hz⟩
    exact ⟨x, congrArg Subtype.val hx⟩

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem regularCentralizerNormMap_involution {γ : (σ).similitudes} {g : (σ).Points S}
    (e : R →ₐ[ℚ] S) (F : R ⊗[ℚ] B γ →ₐ[R] R ⊗[ℚ] A)
    (hF : ∀ z, changeCoefficients e (F z) =
      pointConjugation (D := D) g (j[γ, S] (changeCoefficients e z)))
    (z : R ⊗[ℚ] B γ) :
    F ((τ γ).baseChange R z) = (σ).baseChange R (F z) := by
  apply changeCoefficients_injective e.injective
  rw [hF, (τ γ).changeCoefficients_involution, (σ).changeCoefficients_involution, hF,
    similitudeCentralizerInclusion_involution, pointConjugation_involution]

end ScalarExtension

section Similitudes

variable {R U V : Type} [CommRing R] [Ring U] [Ring V] [Algebra R U] [Algebra R V]
  (ω : AlgebraInvolution R U) (ρ : AlgebraInvolution R V)
  (F : U →ₐ[R] V) (hF : ∀ z, F (ω z) = ρ (F z))

private theorem similitudeMap_injective (hI : Function.Injective F) :
    Function.Injective (ω.map ρ F.toRingHom (RingHom.id R) hF F.commutes) := by
  intro x z hxz
  apply Subtype.ext
  refine Prod.ext (Units.ext (hI ?_)) ?_
  · exact congrArg (fun u : ρ.similitudes => (u.1.1 : V)) hxz
  · exact congrArg (fun u : ρ.similitudes => u.1.2) hxz

private theorem exists_similitudeMap_eq (hI : Function.Injective F) (x : ρ.similitudes)
    (hx : (x.1.1 : V) ∈ F.range) (hx' : ((x.1.1⁻¹ : Vˣ) : V) ∈ F.range) :
    ∃ z, ω.map ρ F.toRingHom (RingHom.id R) hF F.commutes z = x := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hx'
  change F u = (x.1.1 : V) at hu
  change F v = ((x.1.1⁻¹ : Vˣ) : V) at hv
  let w : Uˣ :=
    { val := u
      inv := v
      val_inv := hI (by rw [_root_.map_mul, hu, hv, Units.mul_inv, _root_.map_one])
      inv_val := hI (by rw [_root_.map_mul, hv, hu, Units.inv_mul, _root_.map_one]) }
  have hw : (w, x.1.2) ∈ ω.similitudes := by
    rw [ω.mem_similitudes_iff]
    apply hI
    change F (u * ω u) = F (algebraMap R U (x.1.2 : R))
    rw [_root_.map_mul, hF, F.commutes, hu]
    exact (ρ.mem_similitudes_iff x.val).mp x.property
  exact ⟨⟨(w, x.1.2), hw⟩, Subtype.ext (Prod.ext (Units.ext hu) rfl)⟩

end Similitudes

section TwistedCentralizer

attribute [local instance] baseField_properSpace

variable {p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  (T : TestDatum.{0, 0, 0, 0} c θ nfun j)

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

/-- A geometrically matched norm identifies the rational centralizer over the base field
with the twisted centralizer over the unramified coefficient extension. The geometric
comparison for this isomorphism uses the conjugator from the rational entry to the norm. -/
theorem exists_regularNormTwistedCentralizerEquiv (hdiv : D.IsDivision)
    (t : KottwitzTriple D p T.extension.field.Carrier)
    (hreg : IsRegularRational D t.rational)
    (hnorm : t.HasMatchingNorm (T.extension.frobenius.restrictScalars ℚ)
      (localDegree p θ nfun * j) (T.extension.embedding.restrictScalars ℚ)) :
    letI := T.extension.localData.topology
    ∃ e : ((σ).similitudeCentralizerInvolution t.rational).Points (BaseField p) ≃ₜ*
        twistedCentralizer T.twist t.delta,
      ∃ g : GeometricPoints D.toSecondKindInvolution p,
        g * baseGeometricPoints ((σ).diagonalPoints (BaseField p) t.rational) * g⁻¹ =
          T.extensionGeometricPoints (T.norm t.delta) ∧
        ∀ x, T.extensionGeometricPoints (e x).val =
          g * baseGeometricPoints (((σ).similitudeCentralizerPointsEquiv t.rational
            (BaseField p) x).val) * g⁻¹ := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let := T.extension.localData.fieldT2
  let := extension_isTopologicalRing T
  let R := T.extension.field.Carrier
  let S := PadicAlgCl p
  let δ : T.ExtensionPoints := t.delta
  let y : (σ).Points R := T.norm δ
  let γ := t.rational
  let e := T.extension.embedding.restrictScalars ℚ
  let b := T.extension.baseMap
  let φ := T.extension.frobenius.toAlgHom.restrictScalars ℚ
  rw [KottwitzTriple.HasMatchingNorm, norm_eq_testDatum_norm T] at hnorm
  obtain ⟨g, hg⟩ := isConj_iff.mp hnorm
  have hy : δ * (σ).pointsMap φ y * δ⁻¹ = y := by
    change δ * T.twist y * δ⁻¹ = y
    rw [show y = iteratedNorm T.twist (localDegree p θ nfun * j) δ from norm_eq_iteratedNorm T δ]
    rw [← inv_mul_iteratedNorm_mul T.twist _ δ (twist_iterate_eq_self T δ)]
    group
  obtain ⟨F, hF, hφ⟩ := exists_regularCentralizerNormMap hdiv hreg e hg φ δ hy
  obtain ⟨hI, hRange⟩ := regularCentralizerNormMap_range e hg F hF
  let κ := (τ γ).baseChange R
  let ρ := (σ).baseChange R
  have hInv := regularCentralizerNormMap_involution e F hF
  let f : (τ γ).Points R →* (σ).Points R :=
    κ.map ρ F.toRingHom (RingHom.id R) hInv F.commutes
  have hf_twist (z : (τ γ).Points R) :
      δ * T.twist (f z) * δ⁻¹ = f ((τ γ).pointsMap φ z) := by
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      exact hφ (z.1.1 : R ⊗[ℚ] B γ)
    · apply Units.ext
      change (δ.1.2 : R) * φ (z.1.2 : R) * ((δ.1.2⁻¹ : Rˣ) : R) = φ (z.1.2 : R)
      rw [mul_comm (δ.1.2 : R), mul_assoc, Units.mul_inv, mul_one]
  let bPoints := (τ γ).pointsMap b
  let Ct : Subgroup T.ExtensionPoints := twistedCentralizer T.twist δ
  have hmem (x : (τ γ).Points (BaseField p)) : f (bPoints x) ∈ Ct := by
    let z := bPoints x
    have hz : (τ γ).pointsMap φ z = z := by
      change (τ γ).pointsMap φ ((τ γ).pointsMap b x) = (τ γ).pointsMap b x
      rw [pointsMap_apply_apply, frobenius_comp_baseMap T]
    have h := hf_twist z
    rw [hz] at h
    change (f z)⁻¹ * δ * T.twist (f z) = δ
    calc
      (f z)⁻¹ * δ * T.twist (f z) = (f z)⁻¹ * (δ * T.twist (f z) * δ⁻¹) * δ := by group
      _ = δ := by rw [h]; group
  let f₀ := (f.comp bPoints).codRestrict Ct hmem
  have hI₀ : Function.Injective f₀ := by
    intro x z hxz
    exact (τ γ).pointsMap_injective b.injective
      (similitudeMap_injective κ ρ F hInv hI (congrArg Subtype.val hxz))
  have hsur₀ : Function.Surjective f₀ := by
    intro z
    have hz : z.val⁻¹ * δ * T.twist z.val = δ := z.property
    have hn := iteratedNorm_twistedConj T.twist (localDegree p θ nfun * j) z.val δ
    rw [hz, twist_iterate_eq_self T, ← norm_eq_iteratedNorm T] at hn
    have hn' : Commute y z.val := calc
      y * z.val = z.val * (z.val⁻¹ * y * z.val) := by group
      _ = z.val * y := by rw [← hn]
    have hu : Commute (y.1.1 : R ⊗[ℚ] A) (z.val.1.1 : R ⊗[ℚ] A) :=
      congrArg (fun u : (σ).Points R => (u.1.1 : R ⊗[ℚ] A)) hn'.eq
    have hmem' (u : R ⊗[ℚ] A) (hc : Commute (y.1.1 : R ⊗[ℚ] A) u) : u ∈ F.range := by
      rw [hRange]
      simpa only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] using hc.eq
    obtain ⟨u, hu'⟩ := exists_similitudeMap_eq κ ρ F hInv hI z.val (hmem' _ hu)
      (hmem' _ (Commute.units_inv_right_iff.mpr hu))
    change (τ γ).Points R at u
    have hfu : f u = z.val := hu'
    have hfix : (τ γ).pointsMap φ u = u := by
      apply similitudeMap_injective κ ρ F hInv hI
      change f ((τ γ).pointsMap φ u) = f u
      rw [← hf_twist, hfu]
      calc
        δ * T.twist z.val * δ⁻¹ = z.val * (z.val⁻¹ * δ * T.twist z.val) * δ⁻¹ := by group
        _ = z.val := by rw [hz]; group
    have hsc (a : R) (ha : φ a = a) : a ∈ Set.range b :=
      extensionFrobenius_fixed T a ha
    obtain ⟨x, hx⟩ := (τ γ).exists_pointsMap_eq_of_fixed b.injective φ hsc u hfix
    exact ⟨x, Subtype.ext ((congrArg f hx).trans hfu)⟩
  let : TopologicalSpace (R ⊗[ℚ] A) := moduleTopology R _
  let : TopologicalSpace (R ⊗[ℚ] B γ) := moduleTopology R _
  let : ContinuousAdd (R ⊗[ℚ] A) := IsModuleTopology.toContinuousAdd R _
  let : ContinuousAdd (R ⊗[ℚ] B γ) := IsModuleTopology.toContinuousAdd R _
  have hF_cont : Continuous F := IsModuleTopology.continuous_of_linearMap F.toLinearMap
  have hf_cont : Continuous f :=
    (((hF_cont.units_map F.toMonoidHom).comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  have hf₀_cont : Continuous f₀ :=
    (hf_cont.comp ((τ γ).continuous_pointsMap b (continuous_extension_baseMap T))).subtype_mk _
  let : LocallyCompactSpace (BaseField p) := baseField_locallyCompactSpace p
  let : T2Space ((τ γ).Points (BaseField p)) := (τ γ).points_t2Space _
  let : LocallyCompactSpace ((τ γ).Points (BaseField p)) := (τ γ).points_locallyCompactSpace _
  let : SecondCountableTopology ((τ γ).Points (BaseField p)) :=
    points_secondCountableTopology (τ γ) _
  let : LocallyCompactSpace R := T.extension.localData.localField.toLocallyCompactSpace
  let : T2Space T.ExtensionPoints := (σ).points_t2Space R
  let : LocallyCompactSpace T.ExtensionPoints := (σ).points_locallyCompactSpace R
  let : LocallyCompactSpace Ct :=
    (isClosed_twistedCentralizer_of_continuous T.twist (continuous_twist T) δ).locallyCompactSpace
  let Ehom := continuousMulEquivOfContinuous (G := (τ γ).Points (BaseField p)) (H := Ct)
    (MulEquiv.ofBijective f₀ ⟨hI₀, hsur₀⟩) hf₀_cont
  have hb : e.comp b = baseEmbedding p := embedding_comp_baseMap T
  refine ⟨Ehom, g, ?_, ?_⟩
  · simpa only [baseGeometricPoints, TestDatum.extensionGeometricPoints,
      (σ).pointsMap_diagonalPoints] using hg
  · intro x
    let x₀ := ((σ).similitudeCentralizerPointsEquiv γ (BaseField p) x).val
    let xS := baseGeometricPoints x₀
    change (σ).pointsMap e (f (bPoints x)) = g * xS * g⁻¹
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      change changeCoefficients e (F (changeCoefficients b (x.1.1 : BaseField p ⊗[ℚ] B γ))) =
        ((g * xS * g⁻¹).1.1 : S ⊗[ℚ] A)
      rw [hF, ← pointConjugation_unit (D := D) g xS]
      apply congrArg (pointConjugation (D := D) g)
      have hcoeff (z : BaseField p ⊗[ℚ] B γ) :
          j[γ, S] (changeCoefficients e (changeCoefficients b z)) =
            changeCoefficients (baseEmbedding p) (j[γ, BaseField p] z) := by
        induction z using TensorProduct.inductionOn with
        | tmul s w =>
            simpa only [changeCoefficients_tmul, similitudeCentralizerInclusion_tmul,
              AlgHom.comp_apply] using
              congrArg (fun r : S => r ⊗ₜ[ℚ] (w : A)) (DFunLike.congr_fun hb s)
        | add u v hu hv => simp only [_root_.map_add, hu, hv]
      exact hcoeff (x.1.1 : BaseField p ⊗[ℚ] B γ)
    · apply Units.ext
      change e (b (x.1.2 : BaseField p)) =
        (g.1.2 : S) * baseEmbedding p (x.1.2 : BaseField p) * ((g.1.2⁻¹ : Sˣ) : S)
      rw [mul_comm (g.1.2 : S), mul_assoc, Units.mul_inv, mul_one]
      exact DFunLike.congr_fun hb (x.1.2 : BaseField p)

end TwistedCentralizer

end Langlands.Shimura.KottwitzGlobal
