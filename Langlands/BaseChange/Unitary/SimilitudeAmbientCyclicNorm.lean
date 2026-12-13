import Langlands.BaseChange.Unitary.SimilitudeTorusCyclicDescent

/-! # The two scalar norm equations of an ambient cyclic lift -/

noncomputable section

open Langlands.Global Langlands.GroupScheme.TensorGaloisPoint Langlands.Algebra
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false

variable {k L R K P : Type} [Field k] [Field L] [Algebra k L] [CommRing R] [Algebra k R]
  [Field K] [Field P] [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  {σ : L ≃ₐ[k] L} {l : ℕ}

local notation "ι" => cyclicInclusion k L R
local notation "τ" => coefficientConjugate k L R σ

/-- Write the cyclic product over the left tensor factor as the determinant norm. -/
theorem cyclicOrbitProduct_left [FiniteDimensional k L] (h : IsCyclicAlgebra σ l)
    (x : (L ⊗[k] R)ˣ) :
    cyclicOrbitProduct (Units.map (τ).toMonoidHom) l x =
      Units.map (ι).toMonoidHom (tensorNormUnits k L R x) := by
  let e := Units.mapEquiv (Algebra.TensorProduct.comm k L R).toMulEquiv
  apply e.injective
  exact (cyclicOrbitProduct_map e.toMonoidHom (s := Units.map (τ).toMonoidHom)
    (t := cyclicTensorSigma R σ) cyclicComm_sigma l x).trans
    (cyclicOrbitProduct_tensor h (e x))

/-- Send the centralizer over the extended test algebra to the tensor algebra
with cyclic factor first, leaving the multiplier unchanged. -/
def ambientExchange (k K P L R : Type) [Field k] [Field K] [Field P] [Field L] [CommRing R]
    [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P] [Algebra k L] [Algebra k R] :
    Ambient k K P (L ⊗[k] R) ≃* (L ⊗[k] FixedAlgebra k P R)ˣ × (L ⊗[k] R)ˣ :=
  MulEquiv.prodCongr ((centralizerFlatten k K P (L ⊗[k] R)).trans (cyclicExchange k P L R))
    (MulEquiv.refl _)

local notation "E" => ambientExchange k K P L R
local notation "π₂" => MonoidHom.snd (CentralizerAlgebra k K P (L ⊗[k] R))ˣ (L ⊗[k] R)ˣ
local notation "F" => FixedAlgebra k P R

theorem ambientExchange_fst_include (g : Ambient k K P R) :
    (E (ambientMap ι g)).1 = Units.map (cyclicInclusion k L F).toMonoidHom
      (centralizerFlatten k K P R g.1) := by
  change cyclicExchange k P L R (centralizerFlatten k K P (L ⊗[k] R)
    (Units.map (centralizerMap K P ι).toMonoidHom g.1)) = _
  rw [centralizerFlatten_map, cyclicExchange_include]

theorem ambientExchange_fst_sigma (x : Ambient k K P (L ⊗[k] R)) :
    (E (ambientMap τ x)).1 = Units.map (coefficientConjugate k L F σ).toMonoidHom (E x).1 := by
  change cyclicExchange k P L R (centralizerFlatten k K P (L ⊗[k] R)
    (Units.map (centralizerMap K P τ).toMonoidHom x.1)) = _
  rw [centralizerFlatten_map, cyclicExchange_sigma]
  rfl

private theorem scalar_include_injective : Function.Injective (Units.map (ι).toMonoidHom) :=
  Units.map_injective (Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective)

set_option maxHeartbeats 600000 in
theorem isAmbientCyclicNorm_iff [FiniteDimensional k L] (h : IsCyclicAlgebra σ l)
    (g : Ambient k K P R) (x : Ambient k K P (L ⊗[k] R)) :
    IsAmbientCyclicNorm σ l g x ↔
    tensorNormUnits k L F (E x).1 = centralizerFlatten k K P R g.1 ∧
      tensorNormUnits k L R x.2 = g.2 := by
  let s : Ambient k K P (L ⊗[k] R) →* Ambient k K P (L ⊗[k] R) := ambientMap τ
  have h₁ : (E (cyclicOrbitProduct s l x)).1 =
      Units.map (cyclicInclusion k L F).toMonoidHom (tensorNormUnits k L F (E x).1) :=
    (cyclicOrbitProduct_map (B := Ambient k K P (L ⊗[k] R))
      ((MonoidHom.fst _ _).comp (E).toMonoidHom) (s := s)
      (t := Units.map (coefficientConjugate k L F σ).toMonoidHom)
      (ambientExchange_fst_sigma (K := K) (P := P) (σ := σ)) l x).trans
        (cyclicOrbitProduct_left h (E x).1)
  have h₂ : (E (cyclicOrbitProduct s l x)).2 =
      Units.map (ι).toMonoidHom (tensorNormUnits k L R x.2) :=
    (cyclicOrbitProduct_map (B := Ambient k K P (L ⊗[k] R)) (π₂) (s := s) (t := Units.map (τ).toMonoidHom) (fun _ => rfl) l x).trans
      (cyclicOrbitProduct_left h x.2)
  change cyclicOrbitProduct s l x = ambientMap ι g ↔ _
  rw [← (E).injective.eq_iff, Prod.ext_iff, h₁, h₂, ambientExchange_fst_include,
    scalar_include_injective.eq_iff]
  exact and_congr_right fun _ => (scalar_include_injective (k := k) (L := L) (R := R)).eq_iff

end Langlands.BaseChange.Unitary.SimilitudeTorus
