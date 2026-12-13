import Langlands.BaseChange.Unitary.SimilitudeCyclicResolution
import Langlands.BaseChange.Unitary.SimilitudeTorusCohomology
import Langlands.GroupScheme.TensorGaloisPoint

/-! # Cyclic descent on the two terms of the similitude norm resolution -/

noncomputable section

open NumberField Langlands.Global Langlands.GroupScheme.TensorGaloisPoint
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false

variable {k L R S K P : Type} [Field k] [Field L] [Algebra k L] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [Field K] [Field P] [Algebra k K] [Algebra K P]
  [Algebra k P] [IsScalarTower k K P] {σ : L ≃ₐ[k] L} {l : ℕ}

/-- Regard the centralizer over a test algebra as an extension by `P` alone. -/
abbrev centralizerFlatten (k K P R : Type) [Field k] [Field K] [Field P] [CommRing R]
    [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P] [Algebra k R] :
    (CentralizerAlgebra k K P R)ˣ ≃* (FixedAlgebra k P R)ˣ :=
  Units.mapEquiv (Algebra.TensorProduct.cancelBaseChange k K K P R).toMulEquiv

theorem centralizerFlatten_map (f : R →ₐ[k] S) (x : (CentralizerAlgebra k K P R)ˣ) :
    centralizerFlatten k K P S (Units.map (centralizerMap K P f).toMonoidHom x) =
      fixedUnitMap P f (centralizerFlatten k K P R x) := by
  apply Units.ext
  change Algebra.TensorProduct.cancelBaseChange k K K P S (centralizerMap K P f x.val) =
    fixedMap P f (Algebra.TensorProduct.cancelBaseChange k K K P R x.val)
  induction x.val using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul p a =>
    induction a using TensorProduct.inductionOn with
    | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
    | tmul b r => rfl

local notation "ι" => cyclicInclusion k L R
local notation "τ" => coefficientConjugate k L R σ

/-- Exchange the two field factors to put the cyclic extension first. -/
abbrev cyclicExchange (k K L R : Type) [Field k] [Field K] [Field L] [CommRing R]
    [Algebra k K] [Algebra k L] [Algebra k R] :
    (FixedAlgebra k K (L ⊗[k] R))ˣ ≃* (L ⊗[k] FixedAlgebra k K R)ˣ :=
  Units.mapEquiv (Algebra.TensorProduct.leftComm k K L R).toMulEquiv

theorem cyclicExchange_include (x : (FixedAlgebra k K R)ˣ) :
    cyclicExchange k K L R (fixedUnitMap K ι x) =
      Units.map (cyclicInclusion k L (FixedAlgebra k K R)).toMonoidHom x := by
  apply Units.ext
  change Algebra.TensorProduct.leftComm k K L R (fixedMap K ι x.val) =
    cyclicInclusion k L (FixedAlgebra k K R) x.val
  induction x.val using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add z w hz hw => simp only [map_add, hz, hw]

theorem cyclicExchange_sigma (x : (FixedAlgebra k K (L ⊗[k] R))ˣ) :
    cyclicExchange k K L R (fixedUnitMap K τ x) =
      Units.map (coefficientConjugate k L (FixedAlgebra k K R) σ).toMonoidHom
        (cyclicExchange k K L R x) := by
  apply Units.ext
  change Algebra.TensorProduct.leftComm k K L R (fixedMap K τ x.val) =
    coefficientConjugate k L (FixedAlgebra k K R) σ (Algebra.TensorProduct.leftComm k K L R x.val)
  induction x.val using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul p a =>
    induction a using TensorProduct.inductionOn with
    | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
    | tmul b r => rfl

theorem cyclicComm_sigma (x : (L ⊗[k] R)ˣ) :
    Units.mapEquiv (Algebra.TensorProduct.comm k L R).toMulEquiv (Units.map (τ).toMonoidHom x) =
      cyclicTensorSigma R σ (Units.mapEquiv (Algebra.TensorProduct.comm k L R).toMulEquiv x) := by
  apply Units.ext
  change Algebra.TensorProduct.comm k L R (τ x.val) =
    Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) σ (Algebra.TensorProduct.comm k L R x.val)
  induction x.val using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add z w hz hw => simp only [map_add, hz, hw]

variable [FiniteDimensional k L]

theorem scalarCyclicDescent (h : IsCyclicAlgebra σ l) (hr : CyclicTensorHilbert90 R σ) :
    CyclicUnitDescent (Units.map (ι).toMonoidHom) (Units.map (τ).toMonoidHom) l :=
  (cyclicUnitDescent_tensor h hr).of_equiv (MulEquiv.refl _)
    (Units.mapEquiv (Algebra.TensorProduct.comm k L R).toMulEquiv) (fun _ => rfl) cyclicComm_sigma

theorem fixedCyclicDescent (h : IsCyclicAlgebra σ l)
    (hk : CyclicTensorHilbert90 (FixedAlgebra k K R) σ) :
    CyclicUnitDescent (fixedUnitMap K ι) (fixedUnitMap K τ) l :=
  (scalarCyclicDescent h hk).of_equiv (MulEquiv.refl _) (cyclicExchange k K L R)
    cyclicExchange_include cyclicExchange_sigma

set_option maxHeartbeats 600000 in
theorem ambientCyclicDescent (h : IsCyclicAlgebra σ l)
    (hp : CyclicTensorHilbert90 (FixedAlgebra k P R) σ) (hr : CyclicTensorHilbert90 R σ) :
    CyclicUnitDescent (A := Ambient k K P R) (B := Ambient k K P (L ⊗[k] R))
      (ambientMap (P := P) (K := K) ι) (ambientMap (P := P) (K := K) τ) l := by
  have hc : CyclicUnitDescent (A := (CentralizerAlgebra k K P R)ˣ)
      (B := (CentralizerAlgebra k K P (L ⊗[k] R))ˣ) (Units.map (centralizerMap K P ι).toMonoidHom)
      (Units.map (centralizerMap K P τ).toMonoidHom) l :=
    (fixedCyclicDescent h hp).of_equiv
      (A := (CentralizerAlgebra k K P R)ˣ) (B := (CentralizerAlgebra k K P (L ⊗[k] R))ˣ)
      (i := Units.map (centralizerMap K P ι).toMonoidHom)
      (s := Units.map (centralizerMap K P τ).toMonoidHom) (centralizerFlatten k K P R)
      (centralizerFlatten k K P (L ⊗[k] R)) (centralizerFlatten_map (K := K) (P := P) ι)
      (centralizerFlatten_map (K := K) (P := P) τ)
  exact hc.prod (scalarCyclicDescent h hr)

variable [NumberField k]

theorem fixedCyclicDescent_rational (h : IsCyclicAlgebra σ l) :
    CyclicUnitDescent (fixedUnitMap K (cyclicInclusion k L k))
      (fixedUnitMap K (coefficientConjugate k L k σ)) l :=
  fixedCyclicDescent h (CyclicTensorHilbert90.of_equiv
    ((Algebra.TensorProduct.rid k K K).restrictScalars k) (cyclicTensorHilbert90_field h))

theorem ambientCyclicDescent_rational (h : IsCyclicAlgebra σ l) :
    CyclicUnitDescent (A := Ambient k K P k) (B := Ambient k K P (L ⊗[k] k))
      (ambientMap (P := P) (K := K) (cyclicInclusion k L k))
      (ambientMap (P := P) (K := K) (coefficientConjugate k L k σ)) l :=
  ambientCyclicDescent h (CyclicTensorHilbert90.of_equiv
    ((Algebra.TensorProduct.rid k P P).restrictScalars k) (cyclicTensorHilbert90_field h))
    (cyclicTensorHilbert90_field h)

variable [NumberField K] [NumberField P]

theorem fixedCyclicDescent_adelic (h : IsCyclicAlgebra σ l) :
    CyclicUnitDescent (fixedUnitMap K (cyclicInclusion k L (Adeles k)))
      (fixedUnitMap K (coefficientConjugate k L (Adeles k) σ)) l :=
  fixedCyclicDescent h (cyclicTensorHilbert90_adeles h)

omit [NumberField K] in
theorem ambientCyclicDescent_adelic (h : IsCyclicAlgebra σ l) :
    CyclicUnitDescent (A := Ambient k K P (Adeles k)) (B := Ambient k K P (L ⊗[k] Adeles k))
      (ambientMap (P := P) (K := K) (cyclicInclusion k L (Adeles k)))
      (ambientMap (P := P) (K := K) (coefficientConjugate k L (Adeles k) σ)) l :=
  ambientCyclicDescent h (cyclicTensorHilbert90_adeles h) (exists_unit_div_sigma_of_adeleNorm_eq_one h)

end Langlands.BaseChange.Unitary.SimilitudeTorus
