import Langlands.Covering.KazhdanPatterson.KPLeviCoefficientDescent
import Langlands.Covering.KazhdanPatterson.KPRationalPowerOrbit

/-! # The central remainder in the comparison of unipotent coefficients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape)
open Global KPLeviClass
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {r n : ℕ} {c : ℤ} {K : Type} [Field K] [NumberField K] [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty}

/-- Supported nonidentity unipotent terms with scalar semisimple part. -/
def KPLeviClass.CentralResidual (B : BlockShape r) (S : Set (KTheory.NumberFieldPlace K))
    (x : B.Levi K) : Prop :=
  CoefficientSupport B S x ∧ unipotentOrbit B x ≠ {1} ∧
    ∃ z : Kˣ, kpLeviSemisimple B x = B.blockScalarLevi K (fun _ => z)

namespace KPTraceCoverData

/-- In the one-block case the orbital distribution of the differences vanishes
on a family of distinct powers covering the central remainder. -/
def CentralVanishing (C : KPTraceCoverData hζ r c) (B : BlockShape r)
    (S : Set (KTheory.NumberFieldPlace K)) (a b : KPLeviClass B K → ℂ) : Prop :=
  B.length = 1 → ∃ (ι : Type) (x : ι → B.Levi K),
    (∀ i, KPPrimaryLevi B (x i)) ∧
    Function.Injective (fun i => KPLeviClass.mk B (x i ^ n)) ∧
    (∀ y, CentralResidual B S y → ∃ i, KPLeviClass.mk B (x i ^ n) = KPLeviClass.mk B (y ^ n)) ∧
    C.PowerOrbitVanishing B x (fun i => b (KPLeviClass.mk B (x i ^ n)) - a (KPLeviClass.mk B (x i)))

variable {C : KPTraceCoverData hζ r c} {B : BlockShape r} {S : Set (KTheory.NumberFieldPlace K)}
  {a b : KPLeviClass B K → ℂ} (D : C.CoefficientDescent B S a b)

namespace CoefficientDescent

include D in
theorem linear_translate (h1 : KPMezoAssumptionOne n r c) {x : B.Levi K} (hx : KPPrimaryLevi B x)
    (t : Fin B.length → rootsOfUnity n K) :
    a (KPLeviClass.mk B (translate B x t)) = a (KPLeviClass.mk B x) := by
  have ht := translate_primary B hx t
  have hs : CoefficientSupport B S (translate B x t) ↔ CoefficientSupport B S x := by
    rw [← coefficientSupport_pow_iff B S (NeZero.pos n) ht, translate_pow,
      coefficientSupport_pow_iff B S (NeZero.pos n) hx]
  rw [D.linear, D.linear x, ← kpLeviCoefficientCentralizer_pow B hζ h1 ht, translate_pow,
    kpLeviCoefficientCentralizer_pow B hζ h1 hx, unipotentOrbit_translate, hs]

include D in
theorem linear_fiber (h1 : KPMezoAssumptionOne n r c) {x y : B.Levi K} (hx : KPPrimaryLevi B x)
    (hy : KPPrimaryLevi B y) (he : KPLeviClass.mk B (y ^ n) = KPLeviClass.mk B (x ^ n)) :
    a (KPLeviClass.mk B y) = a (KPLeviClass.mk B x) := by
  have h (i : Fin B.length) : ∃ t : rootsOfUnity n K, IsConj (y i) (GeneralLinear.scalar t.val * x i) :=
    ((hx i).isConj_pow_iff (B.positive i) hζ (h1.block B i) (hy i)).mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp (congrFun he i))
  choose t ht using h
  have hclass : KPLeviClass.mk B y = KPLeviClass.mk B (translate B x t) :=
    funext fun i => ConjClasses.mk_eq_mk_iff_isConj.mpr (ht i)
  exact (congrArg a hclass).trans (D.linear_translate h1 hx t)

include D in
theorem compare_central (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hv : C.CentralVanishing B S a b) (hB : B.length = 1) {y : B.Levi K}
    (hy : CentralResidual B S y) : a (KPLeviClass.mk B y) = b (KPLeviClass.mk B (y ^ n)) := by
  obtain ⟨ι, x, hp, hi, hc, hs⟩ := hv hB
  obtain ⟨i, he⟩ := hc y hy
  have hz := PowerOrbitVanishing.eq_zero B C hr h1 hB hi hs i
  rw [← he, ← D.linear_fiber h1 (hy.1.primary B S) (hp i) he]
  exact (sub_eq_zero.mp hz).symm

/-- It suffices to compare on proper Levis and at nonscalar semisimple parts
and to prove a distribution identity for the remaining power classes. -/
theorem nontrivialComparison_of_vanishing (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hv : C.CentralVanishing B S a b)
    (hsmall : ∀ x, CoefficientSupport B S x → unipotentOrbit B x ≠ {1} →
      ¬(B.length = 1 ∧ ∃ z : Kˣ, kpLeviSemisimple B x = B.blockScalarLevi K (fun _ => z)) →
      let H := kpLeviCoefficientCentralizer B x
      D.u H (unipotentOrbit B x) = D.v (H.comap (kpNumberFieldAdelicProjection C.datum))
        (unipotentOrbit B x)) : D.NontrivialComparison := by
  intro x hs ho
  by_cases hc : B.length = 1 ∧ ∃ z : Kˣ, kpLeviSemisimple B x = B.blockScalarLevi K (fun _ => z)
  · have he := D.compare_central hr h1 hv hc.1 (y := x) ⟨hs, ho, hc.2⟩
    have hx := hs.primary B S
    rw [D.linear, D.cover, coefficientSupport_pow_iff B S (NeZero.pos n) hx,
      ite_eq_left hs, ite_eq_left hs, C.coefficientCentralizer_pow B hr h1 hx,
      unipotentOrbit_pow B hζ h1 hx] at he
    exact he
  · exact hsmall x hs ho hc

end CoefficientDescent
end KPTraceCoverData
end Langlands.KazhdanPatterson
