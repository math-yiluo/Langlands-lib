import Langlands.BaseChange.Unitary.SimilitudeTwistedGramCoordinates

/-! # Change of coefficients for twisted Gram coordinates -/

noncomputable section

open Langlands.CentralSimple Langlands.Shimura Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Algebra (tensorNormUnits)
open Langlands.TraceFormula
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k K P B R L : Type} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Ring B] [Algebra k B] [CommRing R] [Algebra k R] [Field L] [Algebra k L]
  {s : AlgebraInvolution k B} {g : s.similitudes}
  {e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g} {σ : L ≃ₐ[k] L} {l : ℕ}
  {S U : Type} [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]

omit [Algebra k P] [IsScalarTower k K P] in
theorem ambientMap_comp_apply (f : R →ₐ[k] S) (u : S →ₐ[k] U) (x : Ambient k K P R) :
    ambientMap u (ambientMap f x) = ambientMap (u.comp f) x := by
  apply Prod.ext
  · apply Units.ext
    change centralizerMap K P u (centralizerMap K P f x.1.val) = centralizerMap K P (u.comp f) x.1.val
    rw [centralizerMap_comp]
    rfl
  · rfl

private theorem fixedUnit_comp (f : R →ₐ[k] S) (u : S →ₐ[k] U) (x : (FixedAlgebra k K R)ˣ) :
    fixedUnitMap K u (fixedUnitMap K f x) = fixedUnitMap K (u.comp f) x := by
  apply Units.ext
  change fixedMap K u (fixedMap K f x.val) = fixedMap K (u.comp f) x.val
  rw [fixedMap_comp]
  rfl

variable (f : R →ₐ[k] S)
local notation "F" => L ⊗[k] R
local notation "F'" => L ⊗[k] S
local notation "τ" => coefficientConjugate k L R σ
local notation "τ'" => coefficientConjugate k L S σ
local notation "ι" => cyclicInclusion k L R
local notation "ι'" => cyclicInclusion k L S
local notation "φ" => tensorMap k L f

theorem tensorMap_cyclicInclusion : (φ).comp ι = (ι').comp f := by
  ext a
  simp [tensorMap, cyclicInclusion]

omit [Algebra k P] [IsScalarTower k K P] in
theorem ambientMap_tensorMap_comm (x : Ambient k K P (F)) :
    ambientMap φ (ambientMap τ x) = ambientMap τ' (ambientMap φ x) := by
  rw [ambientMap_comp_apply, ambientMap_comp_apply, tensorMap_coefficientConjugate]

theorem fixedUnitMap_cyclicInclusion (d : (FixedAlgebra k K R)ˣ) :
    fixedUnitMap K φ (fixedUnitMap K ι d) = fixedUnitMap K ι' (fixedUnitMap K f d) := by
  rw [fixedUnit_comp, fixedUnit_comp, tensorMap_cyclicInclusion (L := L) f]

variable [FiniteDimensional K P]

def GramReference.map (r : GramReference (R := R) (K := K) e σ l) :
    GramReference (R := S) (K := K) e σ l where
  unit := ambientMap φ r.unit
  parameter := fixedUnitMap K φ r.parameter
  norm_eq := by
    obtain ⟨x, hx, hr⟩ := r.norm_eq
    refine ⟨_, hx.map f, ?_⟩
    unfold IsAmbientCyclicNorm at hr ⊢
    refine (cyclicOrbitProduct_map (B := Ambient k K P (F)) (D := Ambient k K P (F'))
      (s := ambientMap (K := K) (P := P) τ) (t := ambientMap (K := K) (P := P) τ') (ambientMap (K := K) (P := P) φ)
      (ambientMap_tensorMap_comm (σ := σ) (K := K) (P := P) f) l r.unit).symm.trans ?_
    rw [hr,
      ambientMap_comp_apply, ambientMap_comp_apply, tensorMap_cyclicInclusion (L := L) f]
  resolution_eq := by
    refine (resolution_map φ r.unit).trans ?_
    change fixedUnitMap K φ _ = _
    rw [r.resolution_eq, map_div, fixedUnit_comp, fixedUnit_comp, tensorMap_coefficientConjugate]

private theorem coeff_comm (x : ((F) ⊗[k] B)ˣ) :
    coefficientUnits φ (coefficientUnits τ x) = coefficientUnits τ' (coefficientUnits φ x) := by
  apply Units.ext
  change Algebra.TensorProduct.map φ (AlgHom.id k B)
      (Algebra.TensorProduct.map τ (AlgHom.id k B) x.val) =
    Algebra.TensorProduct.map τ' (AlgHom.id k B)
      (Algebra.TensorProduct.map φ (AlgHom.id k B) x.val)
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, ← AlgHom.comp_apply,
    ← Algebra.TensorProduct.map_comp, tensorMap_coefficientConjugate]

private theorem scalar_comm (c : (F)ˣ) :
    Units.map (φ).toMonoidHom (Units.map (τ).toMonoidHom c) =
      Units.map (τ').toMonoidHom (Units.map (φ).toMonoidHom c) := by
  apply Units.ext
  exact DFunLike.congr_fun (tensorMap_coefficientConjugate k L f σ) c.val

variable {y : (s.baseChange (L ⊗[k] R)).similitudes}
local notation "Tw" => coefficientUnits (B := B) τ
local notation "Tw'" => coefficientUnits (B := B) τ'

set_option maxHeartbeats 800000 in
def TwistedGramWitness.map (w : TwistedGramWitness (R := R) (K := K) e σ l y) :
    TwistedGramWitness (R := S) (K := K) e σ l (s.pointsMap φ y) where
  conjugator := coefficientUnits φ w.conjugator
  central := Units.map (centralizerMap K P φ).toMonoidHom w.central
  parameter := fixedUnitMap K φ w.parameter
  norm_eq := by
    have H := congrArg (coefficientUnits φ) w.norm_eq
    have he := similitudeOrderedNorm_map (T := Tw) (S := Tw') (coefficientUnits φ)
      (coeff_comm (σ := σ) f) l ((s.baseChange (F)).underlyingUnit y)
    have hext : coefficientUnits φ (extendUnit (F) (s.underlyingUnit g)) =
        extendUnit (F') (s.underlyingUnit g) := by
      apply Units.ext
      change (φ) 1 ⊗ₜ[k] (s.underlyingUnit g).val = (1 : F') ⊗ₜ[k] (s.underlyingUnit g).val
      rw [map_one]
    rw [map_mul, map_mul, he, hext] at H
    exact H
  multiplier_eq := by
    have he := similitudeOrderedNorm_map (T := Units.map (τ).toMonoidHom)
      (S := Units.map (τ').toMonoidHom) (Units.map (φ).toMonoidHom)
      (scalar_comm (σ := σ) f) l ((s.baseChange (F)).multiplier y)
    refine he.symm.trans ?_
    rw [w.multiplier_eq]
    apply Units.ext
    exact (φ).commutes (s.multiplier g).val
  point_eq := by
    have H := congrArg (coefficientUnits φ) w.point_eq
    rw [map_mul, map_mul, coeff_comm, ← gramCentralizerMap_naturality] at H
    exact H
  gram_eq := by
    rw [← coefficientUnits_leftGram, w.gram_eq]
    exact gramFixedUnits_naturality e φ _

set_option maxHeartbeats 800000 in
theorem IsTwistedGramCoordinate.map {r : GramReference (R := R) (K := K) e σ l}
    {c : NormQuotient k K P R} (hy : IsTwistedGramCoordinate r y c) :
    IsTwistedGramCoordinate (r.map f) (s.pointsMap φ y) (normQuotientMap f c) := by
  obtain ⟨w, a, ha, hc⟩ := hy
  refine ⟨w.map f, fixedUnitMap K f a, ?_, ?_⟩
  · exact IsCyclicResolutionCoordinate.map (B := Ambient k K P (F)) (B' := Ambient k K P (F'))
      (C := (FixedAlgebra k K R)ˣ) (C' := (FixedAlgebra k K S)ˣ)
      (D := (FixedAlgebra k K (F))ˣ) (D' := (FixedAlgebra k K (F'))ˣ)
      (j' := fixedUnitMap K ι') (s' := ambientMap (K := K) (P := P) τ')
      (q' := resolution k K P (F')) (ambientMap (K := K) (P := P) φ) (fixedUnitMap K f) (fixedUnitMap K φ)
      (fixedUnitMap_cyclicInclusion (L := L) f) (ambientMap_tensorMap_comm (σ := σ) (K := K) (P := P) f) (resolution_map (K := K) (P := P) φ) ha
  · rw [← hc]
    rfl

end Langlands.BaseChange.Unitary.SimilitudeTorus
