import Langlands.Algebra.ReducedNormEvaluation
import Langlands.Shimura.PEL.HarrisKottwitzRegularTripleMeasures
import Langlands.Shimura.Unitary.SimilitudeCentralizerTrace
import Mathlib.Algebra.Ring.Action.ConjAct

/-! # The away centralizer of a regular Harris triple -/

noncomputable section

open NumberField Topology
open Langlands.Global Langlands.Shimura.AlgebraInvolution Langlands.TraceFormula
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzGlobal

variable {p : ℕ}

private abbrev AwayGeometricField (v : PrimeToFinitePlace p) :=
  AlgebraicClosure (FiniteCompletion ℚ v.1)

private def awayGeometricCoeff (v : PrimeToFinitePlace p) :
    PrimeToFiniteAdeles p →ₐ[ℚ] AwayGeometricField v :=
  (IsScalarTower.toAlgHom ℚ (FiniteCompletion ℚ v.1) (AwayGeometricField v)).comp
    (DefiniteForms.primeToEvaluation p v)

private def awayGeometricTensor (A : Type) [Ring A] [Algebra ℚ A] (v : PrimeToFinitePlace p) :
    (PrimeToFiniteAdeles p ⊗[ℚ] A) →ₐ[ℚ] (AwayGeometricField v ⊗[ℚ] A) :=
  Algebra.TensorProduct.map (awayGeometricCoeff v) (AlgHom.id ℚ A)

private theorem ext_awayGeometricTensor {A : Type} [Ring A] [Algebra ℚ A]
    [Module.Finite ℚ A] {x y : PrimeToFiniteAdeles p ⊗[ℚ] A}
    (h : ∀ v, awayGeometricTensor A v x = awayGeometricTensor A v y) : x = y := by
  let b := Module.finBasis ℚ A
  let c := b.baseChange (PrimeToFiniteAdeles p)
  apply c.repr.injective
  apply Finsupp.ext
  intro i
  apply Subtype.ext
  funext v
  have hxy := congrArg (fun z => (b.baseChange (AwayGeometricField v)).repr z i) (h v)
  simp only [awayGeometricTensor, Langlands.ReducedNorm.coordinates_naturality] at hxy
  exact (algebraMap (FiniteCompletion ℚ v.1) (AwayGeometricField v)).injective hxy

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}

local notation "σ" => D.rationalInvolution
local notation "B" γ:max => (σ).similitudeCentralizerAlgebra γ
local notation "R" => PrimeToFiniteAdeles p
local notation "L" v:max => AwayGeometricField v
local notation "inc" => Algebra.TensorProduct.includeRight

private def geometricUnitConjugation {v : PrimeToFinitePlace p} (g : (σ).Points (L v)) :
    (L v ⊗[ℚ] A) ≃ₐ[L v] (L v ⊗[ℚ] A) :=
  MulSemiringAction.toAlgEquiv (L v) _
    (ConjAct.toConjAct (((σ).baseChange (L v)).underlyingUnit g))

omit [NumberField K] [IsTotallyComplex K] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem commute_tensor_centre {S : Type} [CommRing S] [Algebra ℚ S]
    (k : K) (z : S ⊗[ℚ] A) : Commute z ((1 : S) ⊗ₜ[ℚ] algebraMap K A k) := by
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
      change (s ⊗ₜ[ℚ] a) * (1 ⊗ₜ[ℚ] algebraMap K A k) =
        (1 ⊗ₜ[ℚ] algebraMap K A k) * (s ⊗ₜ[ℚ] a)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.commutes k a]
  | add z₁ z₂ h₁ h₂ => exact h₁.add_left h₂

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem geometricUnitConjugation_centre {v : PrimeToFinitePlace p}
    (g : (σ).Points (L v)) (k : K) :
    geometricUnitConjugation g ((1 : L v) ⊗ₜ[ℚ] algebraMap K A k) =
      (1 : L v) ⊗ₜ[ℚ] algebraMap K A k := by
  let u := ((σ).baseChange (L v)).underlyingUnit g
  let c : L v ⊗[ℚ] A := (1 : L v) ⊗ₜ[ℚ] algebraMap K A k
  change u.val * c * (u⁻¹ : (L v ⊗[ℚ] A)ˣ).val = c
  rw [(commute_tensor_centre k u.val).eq, mul_assoc, Units.mul_inv, mul_one]

variable {M : Type} [Field M] [Algebra ℚ M] (t : KottwitzTriple D p M)

local notation "γ" => t.rational
local notation "τ" => (σ).similitudeCentralizerInvolution γ
local notation "yAway" => ((σ).baseChange R).underlyingUnit t.away
local notation "a" => (σ).underlyingUnit γ
local notation "j[" S "]" => (σ).similitudeCentralizerInclusion γ S
local notation "AR" => R ⊗[ℚ] A
local notation "BR" => R ⊗[ℚ] B γ

private def IsAwayCentralizerConjugation (F : BR → AR) : Prop :=
  ∀ v : PrimeToFinitePlace p,
    ∃ g : (σ).Points (L v),
      g * (σ).diagonalPoints _ γ * g⁻¹ = (σ).pointsMap (awayGeometricCoeff v) t.away ∧
      ∀ x, awayGeometricTensor A v (F x) =
        geometricUnitConjugation g (j[L v] (awayGeometricTensor (B γ) v x))

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem geometricUnitConjugation_away {v : PrimeToFinitePlace p}
    {g : (σ).Points (L v)}
    (hg : g * (σ).diagonalPoints _ γ * g⁻¹ = (σ).pointsMap (awayGeometricCoeff v) t.away) :
    geometricUnitConjugation g ((1 : L v) ⊗ₜ[ℚ] (a : A)) =
      awayGeometricTensor A v (yAway : AR) := by
  have h := congrArg (fun z : (σ).Points (L v) =>
    (((σ).baseChange (L v)).underlyingUnit z : L v ⊗[ℚ] A)) hg
  exact h

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
/-- Evaluating the power expressions of a rational centralizer basis gives
a linear map whose geometric components are conjugations. -/
private theorem exists_awayCentralizerLinearMap (hdiv : D.IsDivision)
    (hreg : IsRegularRational D γ) (hmatch : t.HasMatchingAwayComponents) :
    ∃ F : BR →ₗ[R] AR, IsAwayCentralizerConjugation t F := by
  classical
  let := D.divisionRingOfIsDivision hdiv
  let := D.finite
  let := D.central
  let b := Module.finBasis ℚ (B γ)
  let bR := b.baseChange R
  have hr (i : Fin (Module.finrank ℚ (B γ))) :
      ∃ c : Fin (Langlands.CentralSimple.reducedDegree K A) → K,
        (b i : A) = ∑ k, c k • (a : A) ^ (k : ℕ) :=
    Langlands.JacquetLanglands.exists_sum_pow_of_commute_regular_division K A hreg
      (((σ).mem_similitudeCentralizerAlgebra_iff γ (b i : A)).mp (b i).property).symm
  choose c hc using hr
  let d (i : Fin (Module.finrank ℚ (B γ))) : R ⊗[ℚ] A :=
    ∑ k, ((1 : R) ⊗ₜ[ℚ] algebraMap K A (c i k)) * (yAway : R ⊗[ℚ] A) ^ (k : ℕ)
  let F := bR.constr R d
  refine ⟨F, fun v => ?_⟩
  obtain ⟨g, hg'⟩ := isConj_iff.mp (hmatch v)
  have hg : g * (σ).diagonalPoints _ γ * g⁻¹ = (σ).pointsMap (awayGeometricCoeff v) t.away := by
    simpa only [awayGeometricCoeff, AlgebraInvolution.pointsMap_apply_apply,
      DefiniteForms.primeToLocalMap] using hg'
  refine ⟨g, hg, ?_⟩
  let C := geometricUnitConjugation g
  let e := awayGeometricTensor A v
  have hy : C ((1 : L v) ⊗ₜ[ℚ] (a : A)) = e (yAway : AR) :=
    geometricUnitConjugation_away t hg
  have hd (i : Fin (Module.finrank ℚ (B γ))) :
      e (d i) = C ((1 : L v) ⊗ₜ[ℚ] (b i : A)) := by
    have hb : (1 : L v) ⊗ₜ[ℚ] (b i : A) =
        ∑ k, ((1 : L v) ⊗ₜ[ℚ] algebraMap K A (c i k)) *
          (((1 : L v) ⊗ₜ[ℚ] (a : A)) ^ (k : ℕ)) := by
      conv_lhs => rw [hc i, TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Algebra.smul_def]
      change inc (algebraMap K A (c i k) * (a : A) ^ (k : ℕ)) =
        inc (algebraMap K A (c i k)) * (inc (a : A)) ^ (k : ℕ)
      rw [_root_.map_mul, map_pow]
    rw [hb]
    simp only [d, map_sum, _root_.map_mul, map_pow, hy]
    apply Finset.sum_congr rfl
    intro k _
    rw [show C ((1 : L v) ⊗ₜ[ℚ] algebraMap K A (c i k)) =
      (1 : L v) ⊗ₜ[ℚ] algebraMap K A (c i k) from geometricUnitConjugation_centre g (c i k)]
    simp only [e, awayGeometricTensor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, _root_.map_one]
  intro x
  rw [← bR.sum_repr x]
  simp only [map_sum, map_smul, F, Module.Basis.constr_basis]
  apply Finset.sum_congr rfl
  intro i _
  have he (r : R) :
      C (j[L v] (awayGeometricTensor (B γ) v (algebraMap R _ r))) =
        algebraMap (L v) _ (awayGeometricCoeff v r) := by
    change C ((awayGeometricCoeff v r) ⊗ₜ[ℚ] (1 : A)) = _
    exact C.commutes _
  have hj :
      j[L v] (awayGeometricTensor (B γ) v (bR i)) = (1 : L v) ⊗ₜ[ℚ] (b i : A) := by
    rw [show bR i = (1 : R) ⊗ₜ[ℚ] b i from Module.Basis.baseChange_apply R b i]
    simp only [awayGeometricTensor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, _root_.map_one,
      AlgebraInvolution.similitudeCentralizerInclusion_tmul]
  let r := bR.repr x i
  change e (r • d i) = C (j[L v] (awayGeometricTensor (B γ) v (r • bR i)))
  have hr : e (algebraMap R (R ⊗[ℚ] A) r) = algebraMap (L v) _ (awayGeometricCoeff v r) := rfl
  rw [Algebra.smul_def r (d i), Algebra.smul_def r (bR i)]
  rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_mul, hr, hd, hj]
  congr 1
  exact (he r).symm

open Langlands.Algebra

private theorem regularTrace_changeCoefficients {S T V : Type} [CommRing S] [Algebra ℚ S]
    [CommRing T] [Algebra ℚ T] [Ring V] [Algebra ℚ V] [Module.Finite ℚ V]
    (f : S →ₐ[ℚ] T) (z : S ⊗[ℚ] V) :
    regularTrace T (T ⊗[ℚ] V) (changeCoefficients f z) =
      f (regularTrace S (S ⊗[ℚ] V) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s z =>
      rw [changeCoefficients_tmul]
      have h (U : Type) [CommRing U] [Algebra ℚ U] (u : U) :
          regularTrace U (U ⊗[ℚ] V) (u ⊗ₜ[ℚ] z) = u * algebraMap ℚ U (regularTrace ℚ V z) := by
        rw [show (u ⊗ₜ[ℚ] z) = u • ((1 : U) ⊗ₜ[ℚ] z) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
        simp only [map_smul, regularTrace_one_tmul, smul_eq_mul]
      rw [h, h, _root_.map_mul, f.commutes]
  | add x y hx hy => simp only [_root_.map_add, hx, hy]

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem regularTrace_geometricUnitConjugation {v : PrimeToFinitePlace p}
    (g : (σ).Points (L v)) (z : L v ⊗[ℚ] A) :
    regularTrace (L v) (L v ⊗[ℚ] A) (geometricUnitConjugation g z) =
      regularTrace (L v) (L v ⊗[ℚ] A) z := by
  let u := ((σ).baseChange (L v)).underlyingUnit g
  change regularTrace (L v) (L v ⊗[ℚ] A) (u.val * z * (u⁻¹ : (L v ⊗[ℚ] A)ˣ).val) = _
  rw [regularTrace_mul_comm _ _ (u.val * z), ← mul_assoc, Units.inv_mul, one_mul]

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem exists_centralizerTraceCoordinates (hdiv : D.IsDivision) {I : Type} [Finite I]
    (b : Module.Basis I ℚ (B γ)) :
    ∃ d : I → B γ, ∀ (S : Type) [CommRing S] [Algebra ℚ S] (x : S ⊗[ℚ] B γ) i,
      (b.baseChange S).repr x i =
        regularTrace S (S ⊗[ℚ] A) (j[S] x * ((1 : S) ⊗ₜ[ℚ] (d i : A))) := by
  classical
  let := D.divisionRingOfIsDivision hdiv
  let := (σ).similitudeCentralizerDivisionRing γ
  let incB := (B γ).val.toLinearMap
  let P := (regularTraceForm ℚ A).comp incB incB
  have hsymm : P.IsSymm := ⟨fun x y => regularTrace_mul_comm ℚ A (x : A) (y : A)⟩
  have hleft : P.SeparatingLeft := by
    intro x hx
    by_contra hn
    have h := hx x⁻¹
    change regularTrace ℚ A ((x : A) * ((x⁻¹ : B γ) : A)) = 0 at h
    rw [← Subalgebra.coe_mul, mul_inv_cancel₀ hn, Subalgebra.coe_one, regularTrace_one] at h
    exact (Nat.cast_ne_zero.mpr (ne_of_gt (Module.finrank_pos : 0 < Module.finrank ℚ A))) h
  have hP : P.Nondegenerate := ⟨hleft, fun x hx => hleft x fun y => (hsymm.eq x y).trans (hx y)⟩
  let d := P.dualBasis hP b
  have hcoord (x : B γ) (i : I) : b.repr x i = regularTrace ℚ A ((x : A) * (d i : A)) := by
    have h := LinearMap.BilinForm.dualBasis_repr_apply hP d x i
    rw [show d = P.dualBasis hP b from rfl, LinearMap.BilinForm.dualBasis_dualBasis _ hsymm b] at h
    exact h
  refine ⟨d, fun S _ _ x i => ?_⟩
  let f := (Finsupp.lapply i).comp (b.baseChange S).repr.toLinearMap
  let g := ((regularTrace S (S ⊗[ℚ] A)).comp
    (LinearMap.mulRight S ((1 : S) ⊗ₜ[ℚ] (d i : A)))).comp j[S].toLinearMap
  suffices f = g from LinearMap.congr_fun this x
  apply (b.baseChange S).ext
  intro k
  change (b.baseChange S).repr (b.baseChange S k) i =
    regularTrace S (S ⊗[ℚ] A) (j[S] (b.baseChange S k) * ((1 : S) ⊗ₜ[ℚ] (d i : A)))
  rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_repr_tmul,
    AlgebraInvolution.similitudeCentralizerInclusion_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, regularTrace_one_tmul, hcoord, Algebra.smul_def, mul_one]

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem exists_awayCentralizerAlgebraMap (hdiv : D.IsDivision)
    (hreg : IsRegularRational D γ) (hmatch : t.HasMatchingAwayComponents) :
    ∃ F : BR →ₐ[R] AR, IsAwayCentralizerConjugation t F := by
  obtain ⟨f, hf⟩ := exists_awayCentralizerLinearMap t hdiv hreg hmatch
  have hone : f 1 = 1 := by
    apply ext_awayGeometricTensor
    intro v
    obtain ⟨g, _, h⟩ := hf v
    rw [h, _root_.map_one, _root_.map_one, _root_.map_one, _root_.map_one]
  have hmul (x z : BR) : f (x * z) = f x * f z := by
    apply ext_awayGeometricTensor
    intro v
    obtain ⟨g, _, h⟩ := hf v
    simp only [h, _root_.map_mul]
  refine ⟨{ toFun := f
            map_one' := hone
            map_mul' := hmul
            map_zero' := f.map_zero
            map_add' := f.map_add
            commutes' := fun r => ?_ }, hf⟩
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hone]

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem exists_awayCentralizerInverse (hdiv : D.IsDivision) (F : BR →ₐ[R] AR)
    (hF : IsAwayCentralizerConjugation t F) :
    ∃ P : AR →ₗ[R] BR, Function.LeftInverse P F ∧
      ∀ z : AR, Commute (yAway : AR) z → F (P z) = z := by
  let b := Module.finBasis ℚ (B γ)
  let bR := b.baseChange R
  obtain ⟨d, hd⟩ := exists_centralizerTraceCoordinates t hdiv b
  let coords := LinearMap.pi fun i =>
    (regularTrace R AR).comp (LinearMap.mulRight R (F ((1 : R) ⊗ₜ[ℚ] d i)))
  let P := bR.equivFun.symm.toLinearMap.comp coords
  have hP (z : AR) (i : Fin (Module.finrank ℚ (B γ))) :
      bR.repr (P z) i = regularTrace R AR (z * F ((1 : R) ⊗ₜ[ℚ] d i)) := by
    exact congrFun (bR.equivFun.apply_symm_apply (coords z)) i
  have hGeom (v : PrimeToFinitePlace p) (g : (σ).Points (L v))
      (hg : ∀ x, awayGeometricTensor A v (F x) =
        geometricUnitConjugation g (j[L v] (awayGeometricTensor (B γ) v x)))
      (z : AR) (w : L v ⊗[ℚ] B γ)
      (hw : geometricUnitConjugation g (j[L v] w) = awayGeometricTensor A v z) :
      awayGeometricTensor (B γ) v (P z) = w := by
    apply (b.baseChange (L v)).repr.injective
    apply Finsupp.ext
    intro i
    rw [awayGeometricTensor, Langlands.ReducedNorm.coordinates_naturality, hP]
    rw [← regularTrace_changeCoefficients]
    change regularTrace (L v) (L v ⊗[ℚ] A)
      (awayGeometricTensor A v (z * F ((1 : R) ⊗ₜ[ℚ] d i))) = _
    rw [_root_.map_mul, ← hw, hg]
    rw [show j[L v] (awayGeometricTensor (B γ) v ((1 : R) ⊗ₜ[ℚ] d i)) =
      (1 : L v) ⊗ₜ[ℚ] (d i : A) by
        simp only [awayGeometricTensor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          _root_.map_one, AlgebraInvolution.similitudeCentralizerInclusion_tmul]]
    rw [← _root_.map_mul, regularTrace_geometricUnitConjugation, hd]
  refine ⟨P, ?_, ?_⟩
  · intro x
    apply ext_awayGeometricTensor
    intro v
    obtain ⟨g, _, hg⟩ := hF v
    exact hGeom v g hg (F x) _ (hg x).symm
  · intro z hz
    apply ext_awayGeometricTensor
    intro v
    obtain ⟨g, hg, h⟩ := hF v
    let C := geometricUnitConjugation g
    let J := Langlands.CentralSimple.baseChangeElementCentralizer (F := ℚ) (L v) (a : A)
    have hcomm := hz.map (awayGeometricTensor A v)
    rw [← geometricUnitConjugation_away t hg] at hcomm
    have hcomm' := hcomm.map C.symm
    change Commute (C.symm (C _)) (C.symm (awayGeometricTensor A v z)) at hcomm'
    rw [C.symm_apply_apply] at hcomm'
    have hmem : C.symm (awayGeometricTensor A v z) ∈
        Subalgebra.centralizer (L v) {((1 : L v) ⊗ₜ[ℚ] (a : A))} := by
      simpa only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] using hcomm'.eq
    let w := J.symm ⟨_, hmem⟩
    have hw : C (j[L v] w) = awayGeometricTensor A v z := by
      have hJ : j[L v] w = C.symm (awayGeometricTensor A v z) :=
        congrArg Subtype.val (J.apply_symm_apply ⟨_, hmem⟩)
      rw [hJ, C.apply_symm_apply]
    rw [h, hGeom v g h z w hw]
    exact hw

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem geometricUnitConjugation_involution {v : PrimeToFinitePlace p}
    (g : (σ).Points (L v)) (z : L v ⊗[ℚ] A) :
    geometricUnitConjugation g ((σ).baseChange (L v) z) =
      (σ).baseChange (L v) (geometricUnitConjugation g z) := by
  let ρ := (σ).baseChange (L v)
  let u := ρ.underlyingUnit g
  let m := scalarUnits (A := L v ⊗[ℚ] A) (ρ.multiplier g)
  have hg : u * ρ.units u = m := (ρ.mem_similitudes_iff_units g.val).mp g.property
  have hu : ρ.units u = u⁻¹ * m := by rw [← hg, inv_mul_cancel_left]
  have hu' : (ρ.units u)⁻¹ = m⁻¹ * u := by rw [hu, mul_inv_rev, inv_inv]
  let z' := u.val * ρ z * (u⁻¹ : (L v ⊗[ℚ] A)ˣ).val
  have hm : Commute m.val z' := Algebra.commutes _ _
  change z' = ρ (u.val * z * (u⁻¹ : (L v ⊗[ℚ] A)ˣ).val)
  rw [ρ.apply_mul, ρ.apply_mul, ← ρ.units_val u, ← ρ.units_val u⁻¹, ρ.units_inv, hu', hu]
  symm
  calc
    _ = (m⁻¹ : (L v ⊗[ℚ] A)ˣ).val * (z' * m.val) := by simp only [z', Units.val_mul, mul_assoc]
    _ = z' := by rw [← hm.eq, ← mul_assoc, Units.inv_mul, one_mul]

private theorem awayGeometricTensor_involution {V : Type} [Ring V] [Algebra ℚ V]
    (ρ : AlgebraInvolution ℚ V) (v : PrimeToFinitePlace p) (x : R ⊗[ℚ] V) :
    awayGeometricTensor V v (ρ.baseChange R x) = ρ.baseChange (L v) (awayGeometricTensor V v x) :=
  ρ.changeCoefficients_involution (awayGeometricCoeff v) x

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem awayCentralizerMap_involution {F : BR →ₐ[R] AR}
    (hF : IsAwayCentralizerConjugation t F) (x : BR) :
    F ((τ).baseChange R x) = (σ).baseChange R (F x) := by
  apply ext_awayGeometricTensor
  intro v
  obtain ⟨g, _, h⟩ := hF v
  rw [h, awayGeometricTensor_involution, awayGeometricTensor_involution, h,
    AlgebraInvolution.similitudeCentralizerInclusion_involution, geometricUnitConjugation_involution]

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem awayCentralizerMap_commute {F : BR →ₐ[R] AR}
    (hF : IsAwayCentralizerConjugation t F) (x : BR) :
    Commute (yAway : AR) (F x) := by
  apply ext_awayGeometricTensor
  intro v
  obtain ⟨g, hg, h⟩ := hF v
  let C := geometricUnitConjugation g
  rw [_root_.map_mul, _root_.map_mul, h, ← geometricUnitConjugation_away t hg,
    ← _root_.map_mul, ← _root_.map_mul]
  apply congrArg C
  let J := Langlands.CentralSimple.baseChangeElementCentralizer (F := ℚ) (L v) (a : A)
  have hmem : j[L v] (awayGeometricTensor (B γ) v x) ∈
      Subalgebra.centralizer (L v) {((1 : L v) ⊗ₜ[ℚ] (a : A))} :=
    (J (awayGeometricTensor (B γ) v x)).property
  simpa only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] using hmem

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem centralizerPointsIncl_pointsMap {S T : Type} [CommRing S] [Algebra ℚ S]
    [CommRing T] [Algebra ℚ T] (f : S →ₐ[ℚ] T) (x : (τ).Points S) :
    (σ).pointsMap f ((σ).similitudeCentralizerPointsEquiv γ S x).val =
      ((σ).similitudeCentralizerPointsEquiv γ T ((τ).pointsMap f x)).val := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change changeCoefficients f (j[S] (((τ).baseChange S).underlyingUnit x : S ⊗[ℚ] B γ)) =
      j[T] (changeCoefficients f (((τ).baseChange S).underlyingUnit x : S ⊗[ℚ] B γ))
    generalize (((τ).baseChange S).underlyingUnit x : S ⊗[ℚ] B γ) = z
    induction z using TensorProduct.inductionOn with
    | tmul s b => rfl
    | add z₁ z₂ h₁ h₂ => simp only [_root_.map_add, h₁, h₂]
  · rfl

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
/-- The prime-to-`p` point centralizer of the away entry is continuously
isomorphic to the rational centralizer's prime-to-`p` points. At each
completion its scalar extension is the given geometric identification. -/
theorem hasRegularAwayCentralizerEquiv (hdiv : D.IsDivision)
    (hreg : IsRegularRational D γ) (hmatch : t.HasMatchingAwayComponents) :
    HasRegularAwayCentralizerEquiv t := by
  obtain ⟨F, hF⟩ := exists_awayCentralizerAlgebraMap t hdiv hreg hmatch
  obtain ⟨P, hP, hP'⟩ := exists_awayCentralizerInverse t hdiv F hF
  let ρ := (σ).baseChange R
  let κ := (τ).baseChange R
  let δ : ρ.similitudes := t.away
  let Cent : Subgroup ρ.similitudes := twistedCentralizer (MonoidHom.id ρ.similitudes) δ
  let f := κ.map ρ F.toRingHom (RingHom.id R) (awayCentralizerMap_involution t hF) F.commutes
  have hf (x : (τ).Points R) : f x ∈ Cent := by
    change f x ∈ twistedCentralizer (MonoidHom.id ρ.similitudes) δ
    rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
    apply Subtype.ext
    refine Prod.ext (Units.ext ?_) (mul_comm _ _)
    exact (awayCentralizerMap_commute t hF (κ.underlyingUnit x : BR)).eq.symm
  let f' := f.codRestrict Cent hf
  have hinj : Function.Injective f' := by
    intro x z hxz
    apply Subtype.ext
    refine Prod.ext (Units.ext (hP.injective ?_)) ?_
    · exact congrArg (fun u : Cent => (ρ.underlyingUnit u.val : AR)) hxz
    · exact congrArg (fun u : Cent => ρ.multiplier u.val) hxz
  have hsurj : Function.Surjective f' := by
    intro z
    let w := ρ.underlyingUnit z.val
    have hcomm : Commute (yAway : AR) (w : AR) := by
      have hz := z.property
      change z.val ∈ twistedCentralizer (MonoidHom.id ρ.similitudes) δ at hz
      rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at hz
      exact congrArg (fun u : (σ).Points R => (ρ.underlyingUnit u : AR)) hz.symm
    have hval := hP' _ hcomm
    have hinv := hP' _ (Commute.units_inv_right_iff.mpr hcomm)
    let q : BRˣ :=
      { val := P w.val
        inv := P (w⁻¹ : ARˣ).val
        val_inv := hP.injective (by rw [_root_.map_mul, hval, hinv, Units.mul_inv, _root_.map_one])
        inv_val := hP.injective (by rw [_root_.map_mul, hinv, hval, Units.inv_mul, _root_.map_one]) }
    have hsim : (q, ρ.multiplier z.val) ∈ κ.similitudes := by
      rw [κ.mem_similitudes_iff]
      apply hP.injective
      change F ((q : BR) * κ (q : BR)) = F (algebraMap R BR (ρ.multiplier z.val : R))
      rw [_root_.map_mul, awayCentralizerMap_involution t hF, F.commutes,
        show F (q : BR) = w.val from hval]
      exact (ρ.mem_similitudes_iff z.val.val).mp z.val.property
    refine ⟨⟨(q, ρ.multiplier z.val), hsim⟩, ?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext (Units.ext hval) rfl))
  let e := MulEquiv.ofBijective f' ⟨hinj, hsurj⟩
  have he_unit (x : (τ).Points R) :
      ρ.underlyingUnit (e x).val = Units.map F.toMonoidHom (κ.underlyingUnit x) := rfl
  have he_mult (x : (τ).Points R) : ρ.multiplier (e x).val = κ.multiplier x := rfl
  let : TopologicalSpace AR := moduleTopology R AR
  let : TopologicalSpace BR := moduleTopology R BR
  let : ContinuousAdd AR := IsModuleTopology.toContinuousAdd R AR
  let : ContinuousAdd BR := IsModuleTopology.toContinuousAdd R BR
  have hf_cont : Continuous F := IsModuleTopology.continuous_of_linearMap F.toLinearMap
  let Ehom : (τ).Points R ≃ₜ* Cent :=
    { toMulEquiv := e
      continuous_toFun := (((hf_cont.units_map F.toMonoidHom).comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _ |>.subtype_mk _
      continuous_invFun := by
        let u : Cent → ARˣ := fun z => ρ.underlyingUnit z.val
        let w : Cent → BRˣ := fun z => κ.underlyingUnit (e.symm z)
        have huw (z : Cent) : Units.map F.toMonoidHom (w z) = u z := by
          rw [← he_unit (e.symm z), e.apply_symm_apply]
        have hP_cont : Continuous P := IsModuleTopology.continuous_of_linearMap P
        have hu : Continuous u :=
          (continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val
        have hw : Continuous w := by
          refine Units.continuous_iff.mpr ⟨?_, ?_⟩
          · refine (hP_cont.comp (Units.continuous_val.comp hu)).congr fun z => ?_
            change P (u z : AR) = (w z : BR)
            rw [← huw z]
            exact hP _
          · refine (hP_cont.comp (Units.continuous_coe_inv.comp hu)).congr fun z => ?_
            change P (↑((u z)⁻¹ : ARˣ) : AR) = (↑((w z)⁻¹ : BRˣ) : BR)
            rw [← huw z, ← _root_.map_inv]
            exact hP _
        apply continuous_induced_rng.mpr
        change Continuous (fun z : Cent => (w z, κ.multiplier (e.symm z)))
        apply hw.prodMk
        have hmult : Continuous (fun z : Cent => ρ.multiplier z.val) :=
          (continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val
        refine hmult.congr fun z => ?_
        simpa only [e.apply_symm_apply, Function.comp_apply] using he_mult (e.symm z) }
  refine ⟨Ehom, fun v => ?_⟩
  obtain ⟨g, hg, h⟩ := hF v
  refine ⟨g, ?_, fun x => ?_⟩
  · simpa only [awayGeometricCoeff, AlgebraInvolution.pointsMap_apply_apply,
      DefiniteForms.primeToLocalMap] using hg
  · change (τ).Points R at x
    simp only [centralizerPointsIncl_pointsMap, DefiniteForms.primeToLocalMap,
      AlgebraInvolution.pointsMap_apply_apply]
    change (σ).pointsMap (awayGeometricCoeff v) (e x).val =
      g * ((σ).similitudeCentralizerPointsEquiv γ (L v)
        ((τ).pointsMap (awayGeometricCoeff v) x)).val * g⁻¹
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      exact h (κ.underlyingUnit x : BR)
    · let mult := Points.multiplier σ (L v)
      change mult ((σ).pointsMap (awayGeometricCoeff v) (e x).val) =
        mult (g * ((σ).similitudeCentralizerPointsEquiv γ (L v)
          ((τ).pointsMap (awayGeometricCoeff v) x)).val * g⁻¹)
      rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, mul_right_comm, mul_inv_cancel, one_mul]
      exact congrArg (Units.map (awayGeometricCoeff v).toMonoidHom) (he_mult x)

end Langlands.Shimura.KottwitzGlobal
