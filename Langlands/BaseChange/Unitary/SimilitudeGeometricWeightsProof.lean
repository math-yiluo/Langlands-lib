import Langlands.BaseChange.Unitary.SimilitudeGeometricWeights
import Langlands.BaseChange.Unitary.SimilitudeGeometricGrouping
import Langlands.BaseChange.Unitary.SimilitudeAdelicClassInvariance

/-! # Geometric weights by averaging the lifting obstruction -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical CompactlySupported ENNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types true
set_option backward.isDefEq.respectTransparency true

section General

variable {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [MeasurableSpace Z] [BorelSpace Z] {Γ : Subgroup Z} {θZ : Z →* Z} {p : Z → Prop}

private theorem weight_constant (d : ℕ)
    (hp : ∀ {x y}, p x → IsTwistedConjugate ⊤ θZ x y → p y)
    (hl : ∀ x, p x → Nonempty (SimilitudeRationalLifts Γ θZ x ≃ Fin d)) :
    SimilitudeFibreWeight Γ θZ p (fun _ _ => False) (fun V => (d : ℂ) * V.toReal) := by
  intro mu f r m a V hm _
  rw [sum_geometricTerms_eq_sum_lifts r a m V hp hm, SimilitudeStableOrbitalSum.value,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨e⟩ := hl _ (a.support.mem_fibre i).1
  rw [Nat.card_congr e, Nat.card_fin, mul_assoc]

local notation "C" => Quotient (similitudeTwistedClassSetoid ⊤ θZ p)

private theorem weight_translation
    {k K P M : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Field P] [NumberField P] [Algebra k K] [Algebra K P] [FiniteDimensional K P]
    [Field M] [NumberField M] [Algebra k M] [IsQuadraticExtension k M] {n l : ℕ}
    (a₀ : SimilitudeNormCohomologyMaps k K P M n l) (rel : Z → Z → Prop)
    (hp : ∀ {x y}, p x → IsTwistedConjugate ⊤ θZ x y → p y)
    (o : C → a₀.upperCocentre.ker)
    (hl : ∀ x (hx : p x), Nonempty (SimilitudeRationalLifts Γ θZ x ≃
      Fin (if o (Quotient.mk _ ⟨x, hx⟩) = 1 then Nat.card a₀.localization.ker else 0)))
    (hv : 2 ∣ n → 2 ∣ l → ∀ b : a₀.upperCocentre.ker, ∃ e : C ≃ C, (∀ c, o (e c) = b * o c) ∧
      ∀ x (hx : p x), ∃ (y : Z) (hy : p y), e (Quotient.mk _ ⟨x, hx⟩) = Quotient.mk _ ⟨y, hy⟩ ∧
        rel x y) :
    SimilitudeFibreWeight Γ θZ p (fun x y => 2 ∣ n ∧ 2 ∣ l ∧ rel x y)
      (fun V => (Nat.card a₀.localization.ker : ℂ) * V.toReal / (Nat.gcd (Nat.gcd 2 n) l : ℂ)) := by
  intro mu f r m a V hm hc
  let A : Type := a₀.upperCocentre.ker
  have ho : Nat.card A = Nat.gcd (Nat.gcd 2 n) l := a₀.upperKernelOrder
  have hd : Nat.card A ∣ 2 := by rw [ho]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  let : Finite A := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero (by decide : 2 ≠ 0) hd)
  rw [← ho]
  refine sum_geometricTerms_of_obstruction r a m V hp hm o (Nat.card a₀.localization.ker) ?_ ?_
  · intro x hx
    have h := hl x hx
    split_ifs at h ⊢ <;> exact h
  intro b
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · have hb : b = 1 := (Nat.card_eq_one_iff_unique.mp h).1.elim _ _
    exact ⟨Equiv.refl _, fun _ => by simp [hb], fun x hx => ⟨x, hx, rfl, rfl⟩⟩
  · have h2 := h.symm.trans ho
    have hn : 2 ∣ n := by rw [h2]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have hl' : 2 ∣ l := by rw [h2]; exact Nat.gcd_dvd_right _ _
    obtain ⟨e, he, he'⟩ := hv hn hl' b
    refine ⟨e, he, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy, hr⟩ := he' x hx
    exact ⟨y, hy, hxy, hc x y hx hy ⟨hn, hl', hr⟩⟩

end General

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H
local notation "Γ₁" => rationalNormOneSubgroup k G
local notation "Γσ" => rationalNormOneSubgroup k H
local notation "θ" => (normOneAut k τ).toMonoidHom
local notation "baseFibre[" g ", " x "]" => IsSimilitudeAdelicStableClass (k := k) g (x : X)
local notation "upperFibre[" g ", " y "]" => IsSimilitudeAdelicNormClass (k := k) j τ l g (y : Y)

private theorem elimCohomology (g : RationalGroupPoints k G) (d : ℕ)
    (h : SimilitudeNormFibreCohomology D g d) (R : ℕ → Prop)
    (hr : ∀ (K P : Type) [Field K] [Field P] [NumberField K] [NumberField P]
      [Algebra k K] [Algebra K P] [Algebra M P] [Algebra k P] [IsScalarTower k K P]
      [IsScalarTower k M P] [IsQuadraticExtension K P] [FiniteDimensional k K]
      [FiniteDimensional K P] (C : SimilitudeRegularCentralizerFields D K P g)
      (a : SimilitudeNormCohomologyMaps k K P M n l),
      SimilitudeFibreObstruction D K P g C a → R (Nat.card a.localization.ker)) : R d := by
  refine h.elim fun K h => h.elim fun P h => h.elim fun fK h => h.elim fun fP h =>
    h.elim fun nK h => h.elim fun nP h => h.elim fun aK h => h.elim fun aKP h =>
    h.elim fun aMP h => h.elim fun aP h => h.elim fun tK h => h.elim fun tM h =>
    h.elim fun hq h => h.elim fun fk h => h.elim fun fp h => h.elim fun C h =>
    h.elim fun a h => h.2.elim fun q => ?_
  exact h.1.symm ▸ hr K P C a q

section Variation

variable {K P : Type} [Field K] [Field P] [NumberField K] [NumberField P]
  [Algebra k K] [Algebra K P] [Algebra M P] [Algebra k P] [IsScalarTower k K P]
  [IsScalarTower k M P] [IsQuadraticExtension K P] [FiniteDimensional k K]
  [FiniteDimensional K P] {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
  {C : SimilitudeRegularCentralizerFields D K P g}
  {a : SimilitudeNormCohomologyMaps k K P M n l} (q : SimilitudeFibreObstruction D K P g C a)

omit [IsScalarTower k M P] [IsQuadraticExtension K P] in
private theorem weight_variation (hn : 2 ∣ n) (hl : 2 ∣ l) (b : a.upperCocentre.ker) :
    ∃ e : SimilitudeTwistedAdelicClasses D g ≃ SimilitudeTwistedAdelicClasses D g,
      (∀ c, q.obstruction (e c) = b * q.obstruction c) ∧
      ∀ (x : Y) (hx : upperFibre[g, x]), ∃ (y : Y) (hy : upperFibre[g, y]),
        e (Quotient.mk _ ⟨x, hx⟩) = Quotient.mk _ ⟨y, hy⟩ ∧
        SimilitudeSameAwayFromStabilizer D x y := by
  refine (q.stabilizerVariation hn hl b).elim fun e h => ?_
  refine ⟨e, h.1, fun x hx => ?_⟩
  refine (h.2 x hx).elim fun y h => h.elim fun hy h => h.elim fun _ h => ?_
  exact ⟨y, hy, h.1, h.2.1⟩

private theorem weight_invariance (g : RationalGroupPoints k G) {y z : Y}
    (hy : upperFibre[g, y]) (hz : IsTwistedConjugate ⊤ θ y z) : upperFibre[g, z] := by
  have ht : (τ) ^ l = 1 := by
    rw [← unitGaloisAutHom_apply, ← _root_.map_pow, D.cyclic.pow_eq_one, _root_.map_one]
  exact isSimilitudeAdelicNormClass_of_twistedConjugate j τ l ht g hy hz

include q
omit [IsScalarTower k M P] [IsQuadraticExtension K P] in
private theorem weight_below :
    SimilitudeFibreWeight Γ₁ (MonoidHom.id X) (fun x => baseFibre[g, x]) (fun _ _ => False)
      (fun V => (Nat.card a.localization.ker : ℂ) * V.toReal) :=
  weight_constant (Z := X) (Γ := Γ₁) (θZ := MonoidHom.id X) (p := fun x => baseFibre[g, x])
    (Nat.card a.localization.ker)
    (fun {x y} => isSimilitudeAdelicStableClass_of_conjugate g (x := x) (y := y))
    q.downstairsLifts

set_option maxHeartbeats 1350000 in
omit [IsScalarTower k M P] [IsQuadraticExtension K P] in
private theorem weight_above :
    SimilitudeFibreWeight Γσ θ (fun y => upperFibre[g, y])
      (fun y z => 2 ∣ n ∧ 2 ∣ l ∧ SimilitudeSameAwayFromStabilizer D y z)
      (fun V => (Nat.card a.localization.ker : ℂ) * V.toReal / (Nat.gcd (Nat.gcd 2 n) l : ℂ)) := by
  have hv := weight_variation D q
  dsimp only [SimilitudeTwistedAdelicClasses] at hv
  with_reducible
    refine weight_translation (Z := Y) (Γ := Γσ) (θZ := θ) (p := fun y => upperFibre[g, y])
      a (SimilitudeSameAwayFromStabilizer D)
      (fun {y z} => weight_invariance D g (y := y) (z := z))
      q.obstruction ?_ ?_
  · with_reducible exact q.upstairsLifts
  · with_reducible exact hv

end Variation

/-- The arithmetic factors on the two geometric sides. -/
theorem similitudeGeometricWeights : SimilitudeGeometricWeights D := by
  intro g d h
  refine elimCohomology D g d h (fun d =>
    SimilitudeFibreWeight Γ₁ (MonoidHom.id X) (fun x => baseFibre[g, x]) (fun _ _ => False)
      (fun V => (d : ℂ) * V.toReal) ∧
    SimilitudeFibreWeight Γσ θ (fun y => upperFibre[g, y])
      (fun y z => 2 ∣ n ∧ 2 ∣ l ∧ SimilitudeSameAwayFromStabilizer D y z)
      (fun V => (d : ℂ) * V.toReal / (Nat.gcd (Nat.gcd 2 n) l : ℂ))) ?_
  intro K P _ _ _ _ _ _ _ _ _ _ _ _ _ C a q
  exact ⟨weight_below D q, weight_above D q⟩

end Langlands.BaseChange.Unitary
