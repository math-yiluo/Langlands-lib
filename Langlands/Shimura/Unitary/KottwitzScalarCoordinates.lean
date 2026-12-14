import Langlands.Shimura.Unitary.KottwitzRegularChartFromCore
import Langlands.LocalField.PadicBridge
import Langlands.LocalField.RingEquivTransport

/-! # The unramified scalar algebra of the Kottwitz chart -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

open NumberField Langlands.BaseChange Langlands.BaseChange.Unitary Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Shimura.KottwitzUnramified
open scoped WithZero

namespace Langlands.Shimura.KottwitzLocal

section Transport


variable {F K A B : Type*} [Field F] [Field K]
  [CommRing A] [CommRing B] [Algebra F A] [Algebra K B]

/-- Transport scalar-linear automorphisms along a scalar-compatible ring equivalence. -/
def transportGenerator (α : F ≃+* K) (e : A ≃+* B)
    (he : ∀ x : F, e (algebraMap F A x) = algebraMap K B (α x)) :
    (A ≃ₐ[F] A) →* (B ≃ₐ[K] B) where
  toFun g := AlgEquiv.ofRingEquiv (f := e.symm.trans (g.toRingEquiv.trans e)) fun x => by
    change e (g (e.symm (algebraMap K B x))) = algebraMap K B x
    rw [← α.apply_symm_apply x, ← he, e.symm_apply_apply, g.commutes]
  map_one' := by
    ext x
    exact e.apply_symm_apply x
  map_mul' g h := by
    ext x
    change e (g (h (e.symm x))) = e (g (e.symm (e (h (e.symm x)))))
    rw [e.symm_apply_apply]

@[simp]
theorem transportGenerator_apply (α : F ≃+* K) (e : A ≃+* B)
    (he : ∀ x : F, e (algebraMap F A x) = algebraMap K B (α x))
    (g : A ≃ₐ[F] A) (x : B) :
    transportGenerator α e he g x = e (g (e.symm x)) := rfl

theorem isCyclicAlgebra_transportGenerator [Module.Finite K B] [IsReduced B]
    (α : F ≃+* K) (e : A ≃+* B)
    (he : ∀ x : F, e (algebraMap F A x) = algebraMap K B (α x))
    {g : A ≃ₐ[F] A} {l : ℕ} (hg : IsCyclicAlgebra g l) :
    IsCyclicAlgebra (transportGenerator α e he g) l := by
  have hr := Algebra.finrank_eq_of_equiv_equiv α e (RingHom.ext fun x => (he x).symm)
  refine ⟨inferInstance, hr.symm.trans hg.2.1, inferInstance, ?_, ?_⟩
  · rw [orderOf_injective _ _ g, hg.2.2.2.1]
    intro g₁ g₂ h
    ext x
    have hx := congrArg (fun t : B ≃ₐ[K] B => t (e x)) h
    exact e.injective (by simpa only [transportGenerator_apply, e.symm_apply_apply] using hx)
  · intro y hy
    have hx : g (e.symm y) = e.symm y := e.injective (by simpa using hy)
    obtain ⟨x, hx⟩ := hg.2.2.2.2 _ hx
    exact ⟨α x, (he x).symm.trans (by rw [hx, e.apply_symm_apply])⟩

end Transport

namespace FrobeniusExtension

universe uU
variable {p l : ℕ} [Fact p.Prime] (D : FrobeniusExtension.{uU} p l)

local instance : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _
local instance : ValuativeRel (BaseField p) := FiniteCompletion.valuativeRel (rationalPrimePlace p)
local instance : IsNonarchimedeanLocalField (BaseField p) :=
  FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
local instance (S : PadicField.{uU} p) : CharZero S.Carrier := Algebra.charZero_of_charZero (Padic p) _

local instance : Algebra ℚ (BaseField p) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)

abbrev scalarAlgebra : Algebra (BaseField p) D.field.Carrier := D.baseMap.toRingHom.toAlgebra
attribute [local instance] scalarAlgebra

theorem valuation_baseMap (x : BaseField p) : D.localData.discreteValuation (D.baseMap x) =
    (LocalFieldData.ofInstances (BaseField p)).discreteValuation x := by
  let T := PadicField.rationalTopologicalData p
  have hT : T.ramificationIndex = 1 := by
    have h := T.ramificationIndex_mul_residueDegree
    change _ = Module.finrank (Padic p) (Padic p) at h
    rw [Module.finrank_self] at h
    exact Nat.eq_one_of_dvd_one ⟨_, h.symm⟩
  have he : T.discreteValuation (baseFieldEquiv p x) =
      (LocalFieldData.ofInstances (BaseField p)).discreteValuation x :=
    @LocalField.normalizedMultiplicativeValuation_map (BaseField p) _
      (FiniteCompletion.valuativeRel (rationalPrimePlace p)) _
      (FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)) (Padic p) _ _ _ _
      (baseFieldEquiv p).toRingEquiv
      (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).symm.continuous
      (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).continuous x
  rw [← he]
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, map_zero]; exact (map_zero T.discreteValuation).symm
  have h : D.localData.ord (D.baseMap x) = T.ord (baseFieldEquiv p x) := by
    refine (D.localData.ord_algebraMap (baseFieldEquiv p x)).trans ?_
    have ht := T.ord_algebraMap (baseFieldEquiv p x)
    rw [hT] at ht
    rw [D.unramified]
    exact ht.symm
  have hh := congrArg Neg.neg h
  simp only [PadicField.TopologicalData.ord, neg_neg] at hh
  have hx' := D.localData.discreteValuation.ne_zero_iff.mpr (show D.baseMap x ≠ 0 by simpa using D.baseMap.injective.ne hx)
  have hx'' := T.discreteValuation.ne_zero_iff.mpr (show baseFieldEquiv p x ≠ 0 by simpa using (baseFieldEquiv p).injective.ne hx)
  simpa only [WithZero.exp_log hx', WithZero.exp_log hx''] using congrArg WithZero.exp hh

theorem scalarFinite : Module.Finite (BaseField p) D.field.Carrier := by
  refine Module.Finite.of_equiv_equiv (baseFieldEquiv p).symm.toRingEquiv
    (RingEquiv.refl _) ?_
  ext x
  change D.baseMap ((baseFieldEquiv p).symm x) = algebraMap ℚ_[p] _ x
  simp [baseMap]

/-- Regard the unramified field as a product with one component. -/
abbrev scalarCoordinates : UnramifiedEtaleCoordinates.{0,uU} (BaseField p) where
  I := Unit
  B _ := D.field.Carrier
  algebra _ := D.scalarAlgebra
  finiteOver _ := D.scalarFinite
  localData _ := D.localData.toLocalFieldData
  unramified _ := D.valuation_baseMap

/-- Evaluation at the unique component. -/
def scalarEquiv : D.scalarCoordinates.L ≃ₐ[BaseField p] D.field.Carrier :=
  AlgEquiv.funUnique (BaseField p) Unit _

private theorem scalar_compat (s : ℚ_[p]) :
    D.scalarEquiv.symm (algebraMap ℚ_[p] D.field.Carrier s) =
      algebraMap (BaseField p) D.scalarCoordinates.L ((baseFieldEquiv p).symm s) := by
  apply D.scalarEquiv.injective
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
  change _ = D.baseMap ((baseFieldEquiv p).symm s)
  simp [baseMap]

/-- Arithmetic Frobenius transported to the singleton product. -/
def scalarGenerator : D.scalarCoordinates.L ≃ₐ[BaseField p] D.scalarCoordinates.L :=
  transportGenerator (baseFieldEquiv p).symm.toRingEquiv D.scalarEquiv.symm.toRingEquiv
    D.scalar_compat D.frobenius

theorem scalarGenerator_cyclic : IsCyclicAlgebra D.scalarGenerator l := by
  have : Module.Finite (BaseField p) D.scalarCoordinates.L :=
    Module.Finite.of_equiv_equiv (baseFieldEquiv p).symm.toRingEquiv D.scalarEquiv.symm.toRingEquiv
      (RingHom.ext fun x => (D.scalar_compat x).symm)
  exact isCyclicAlgebra_transportGenerator (baseFieldEquiv p).symm.toRingEquiv D.scalarEquiv.symm.toRingEquiv D.scalar_compat D.cyclic

theorem scalarEquiv_generator (s : D.scalarCoordinates.L) :
    D.scalarEquiv (D.scalarGenerator s) = D.frobenius (D.scalarEquiv s) :=
  D.scalarEquiv.apply_symm_apply _

end FrobeniusExtension
end Langlands.Shimura.KottwitzLocal
