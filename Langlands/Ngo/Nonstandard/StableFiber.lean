import Langlands.Ngo.Nonstandard.PerverseTrace
import Langlands.Ngo.Nonstandard.StablePowers
import WeilConjectures.WeilSheaf.TraceFunctionVanishing

/-! # Stable scheme realizations of arithmetic stalks -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u

open CategoryTheory AlgebraicGeometry Langlands.Henniart.Laumon
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting GroupScheme GaloisPoint

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (x : X.left.finitePoints) (C : Db ℓ X.left)

local instance : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
local instance : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
local instance : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›

/-- Local geometric Frobenius on an ordinary cohomology stalk. -/
def arithmeticStalk (i : ℤ) : FrobeniusModule.{u + 1, 0} (PadicAlgCl ℓ) :=
  ((WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj C)).stalk x

/-- The alternating sum of traces of the same power on all stalk degrees. -/
def localPowerTrace (m : ℕ) : PadicAlgCl ℓ :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl ℓ) _
    ((arithmeticStalk ℓ X x C i).frobeniusEnd ^ m)

theorem arithmeticTrace_eq_localPowerTrace (n : ℕ)
    (y : X.hom.fieldPoints (FiniteField.galoisExtension k n))
    (hy : y.1.base (IsLocalRing.closedPoint _) = x.1) :
    arithmeticTrace ℓ X n y C = localPowerTrace ℓ X x C (n / X.hom.degreeOver x.1) := by
  unfold arithmeticTrace WeilComplex.traceFunction localPowerTrace
  apply finsum_congr
  intro i
  rw [WeilSheaf.traceFunction_eq_trace_frobeniusEnd_stalk_pow _ n y x hy]
  rfl

theorem localPowerTrace_eq_iff (F : Db ℓ X.left) :
    (∀ n : ℕ, 0 < n → ∀ y : X.hom.fieldPoints (FiniteField.galoisExtension k n),
      y.1.base (IsLocalRing.closedPoint _) = x.1 → arithmeticTrace ℓ X n y C = arithmeticTrace ℓ X n y F) ↔
      ∀ m : ℕ, 0 < m → localPowerTrace ℓ X x C m = localPowerTrace ℓ X x F m := by
  have hd : X.hom.degreeOver x.1 ≠ 0 := X.hom.degreeOver_ne_zero x.2
  constructor
  · intro h m hm
    obtain ⟨y, hy⟩ := X.hom.exists_fieldPoints_base_eq_of_degreeOver_dvd
      (mul_ne_zero hm.ne' hd) x.2 (dvd_mul_left _ _)
    have he := h _ (Nat.mul_pos hm (Nat.pos_of_ne_zero hd)) y hy
    rwa [arithmeticTrace_eq_localPowerTrace ℓ X x C _ y hy,
      arithmeticTrace_eq_localPowerTrace ℓ X x F _ y hy, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd)] at he
  · intro h n hn y hy
    have hv := X.hom.degreeOver_dvd_of_fieldPoints n y
    rw [hy] at hv
    rw [arithmeticTrace_eq_localPowerTrace ℓ X x C n y hy,
      arithmeticTrace_eq_localPowerTrace ℓ X x F n y hy]
    exact h _ (Nat.div_pos (Nat.le_of_dvd hn hv) (Nat.pos_of_ne_zero hd))

variable {E : Type u} [Field E] [Finite E] [Fact (ringChar E).Prime] [Fact (ringChar E ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure E)).Prime] [Fact (ringChar (AlgebraicClosure E) ≠ ℓ)]
  (G : CommGroupScheme (Spec (.of E))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
  {Y : Over (Spec (.of E))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (a : SchemeAction G.toGrp Y)

/-- A Frobenius-equivariant identification in each degree with the translation
invariants on a scheme presentation over a finite field. -/
def IsStableFiber : Prop :=
  ∀ i, ∃ e : (arithmeticStalk ℓ X x C i).carrier ≃ₗ[PadicAlgCl ℓ] compactCharacterSpace ℓ E G a 1 i,
    e.conj (arithmeticStalk ℓ X x C i).frobeniusEnd = (stableFrobenius ℓ E G a i).toLinearMap

theorem IsStableFiber.powerTrace (h : IsStableFiber ℓ X x C G a) (m : ℕ) :
    localPowerTrace ℓ X x C m = stablePowerTrace ℓ E G a m := by
  unfold localPowerTrace stablePowerTrace degreeCharacterTrace
  apply finsum_congr
  intro i
  obtain ⟨e, he⟩ := h i
  let F := (arithmeticStalk ℓ X x C i).frobeniusEnd
  have hf : e.conjRingEquiv F = (stableFrobenius ℓ E G a i).toLinearMap := he
  rw [← hf, ← map_pow e.conjRingEquiv]
  exact congrArg ((i.negOnePow : ℤ) • ·) (LinearMap.trace_conj' (F ^ m) e).symm

theorem IsStableFiber.trace (h : IsStableFiber ℓ X x C G a) :
    localPowerTrace ℓ X x C 1 = stableTrace ℓ E G a :=
  (h.powerTrace ℓ X x C G a 1).trans (stablePowerTrace_one ℓ E G a)

end Langlands.Ngo.Nonstandard
