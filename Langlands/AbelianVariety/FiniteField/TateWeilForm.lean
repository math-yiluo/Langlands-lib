import Langlands.AbelianScheme.PolarizedFiniteLevel.Data
import Langlands.AbelianScheme.Tate.PrimeMonodromy
import Langlands.AbelianScheme.Tate.PrimeTwistNormalization
import Langlands.AbelianScheme.Tate.TwistMonodromyUnits
import Langlands.AbelianScheme.Tate.TwistRationalPrimeTransport
import Langlands.AbelianScheme.Tate.TwistRankProof
import Langlands.AbelianScheme.Tate.WeilGeometricTransportProof
import Langlands.AbelianScheme.Tate.WeilPrimeRationalPolarizationNondegeneracyProof
import Langlands.AbelianScheme.Tate.WeilRationalPolarizationAlternationProof
import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.AlgebraicGeometry.Picard.FiniteWeilAlternationProof

/-! # The scalar Weil form and finite prime Tate levels -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.AbelianVariety

open AbelianScheme AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard

variable {k : Type u} [Field k] {A : AbelianScheme (Spec (.of k))}
  (P : Prerequisites.{u}) (W : DualWitness A)
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  (ℓ : ℕ) [Fact ℓ.Prime]

set_option quotPrecheck false

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "Ω" => AlgebraicClosure k
local notation "sₖ" => Spec.algebraMap k (AlgebraicClosure k)
local notation "Tₖ" => Over.mk (Spec.algebraMap k (AlgebraicClosure k))
local notation "Rₖ" => Γ((Over.mk (Spec.algebraMap k (AlgebraicClosure k))).left, ⊤)
local notation "V" => Tate.PrimeAdic.Rational A Tₖ ℓ
local notation "Λ" => Tate.PrimeAdic.Integral A Tₖ ℓ
local notation "i" => Tate.PrimeAdic.toRational A Tₖ ℓ
local notation "sectionRingEquiv" =>
  (Scheme.ΓSpecIso (CommRingCat.of (AlgebraicClosure k))).commRingCatIsoToRingEquiv

local notation "intPair" => primeWeilAlongHomBilinearMap P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
  W.inverseBundle W.evaluation compatibility Tₖ ℓ
local notation "ratPair" => primeRationalWeilAlongHomBilinearMap P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
  W.inverseBundle W.evaluation compatibility Tₖ ℓ

/-- The finite Weil form obtained by applying a homomorphism to the dual in
the second argument of the finite Weil pairing. -/
abbrev tateFiniteWeilForm (lam : A ⟶ W.dual P) (N : ℕ) (x y : Tate.Level A Tₖ N) :=
  finiteWeilLevelBilinearMap P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle
    W.evaluation N Tₖ x (Tate.levelMap Tₖ lam N y)

private def twistBasis (hℓ : (ℓ : k) ≠ 0) : ℤ_[ℓ] ≃ₗ[ℤ_[ℓ]] TateTwist.Integral Ω ℓ := by
  have h : (ℓ : Ω) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (algebraMap k Ω)).mpr hℓ
  exact Classical.choice (TateTwist.integralRankOne Ω ℓ inferInstance h)

private abbrev twistComparison :
    TateTwist.Integral Rₖ ℓ ≃ₗ[ℤ_[ℓ]] TateTwist.Integral Ω ℓ :=
  TateTwist.mapEquiv ℓ sectionRingEquiv

private abbrev rationalTwistComparison :
    TateTwist.Rational Rₖ ℓ ≃ₗ[ℚ_[ℓ]] TateTwist.Rational Ω ℓ :=
  (twistComparison (k := k) ℓ).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _

private abbrev scalarTwist (hℓ : (ℓ : k) ≠ 0) :
    TateTwist.Rational Ω ℓ ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
  (TateTwist.primeTwistTrivialization ℓ (twistBasis ℓ hℓ)).symm

/-- The rational Weil form along a map to the dual, valued in the prime-adic
field using a choice of basis of the geometric twist. -/
def tateRationalWeilForm (hℓ : (ℓ : k) ≠ 0) (lam : A ⟶ W.dual P) :
    LinearMap.BilinForm ℚ_[ℓ] V :=
  (ratPair lam).compr₂
    (((rationalTwistComparison (k := k) ℓ).trans (scalarTwist ℓ hℓ)).toLinearMap)

/-- Along a polarization the rational Weil form is alternating and nondegenerate. -/
theorem tateRationalWeilForm_properties (hℓ : (ℓ : k) ≠ 0) (lam : A ⟶ W.dual P)
    (hlam : W.IsPolarization P lam) :
    let b := tateRationalWeilForm P W compatibility ℓ hℓ lam
    b.IsAlt ∧ b.Nondegenerate := by
  let e := (rationalTwistComparison (k := k) ℓ).trans (scalarTwist ℓ hℓ)
  have hℓ' : (ℓ : Ω) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (algebraMap k Ω)).mpr hℓ
  have halt : (ratPair lam).IsAlt := primeRationalWeilAlongPolarization_isAlt
    P.preservation P.square P.universality P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability compatibility relativeFiniteWeilAlternation W.hasDual
    W.geometry W.inverseBundle W.evaluation Tₖ lam hlam ℓ
  have hnd : (ratPair lam).Nondegenerate := primeRationalPolarizationWeilNondegeneracy
    P.preservation P.square P.universality P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability compatibility Sₖ A W.hasDual W.geometry
    W.inverseBundle W.evaluation lam hlam Ω sₖ ℓ hℓ'
  refine ⟨fun x => ?_, ⟨fun x hx => hnd.1 x ?_, fun y hy => hnd.2 y ?_⟩⟩
  · change e (ratPair lam x x) = 0
    rw [halt x, map_zero]
  · intro y
    exact e.injective ((hx y).trans e.map_zero.symm)
  · intro x
    exact e.injective ((hy x).trans e.map_zero.symm)

private theorem evaluation_intPair (lam : A ⟶ W.dual P) (n : ℕ) (x y : Λ) :
    TateTwist.evaluation Rₖ ℓ n (intPair lam x y) =
      tateFiniteWeilForm P W lam (ℓ ^ n)
        (Tate.PrimeAdic.evaluation A Tₖ ℓ n x) (Tate.PrimeAdic.evaluation A Tₖ ℓ n y) := by
  exact (evaluation_primeWeilAlongHomBilinearMap P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
    W.inverseBundle W.evaluation compatibility Tₖ ℓ lam n x y).trans
      (finiteWeilLevelBilinearMap_alongHom P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
        W.inverseBundle W.evaluation lam (ℓ ^ n) Tₖ
        (Tate.PrimeAdic.evaluation A Tₖ ℓ n x) (Tate.PrimeAdic.evaluation A Tₖ ℓ n y)).symm

/-- Vanishing of the scalar form on rationalized integral vectors forces
vanishing of the finite Weil form on their reductions at every level. -/
theorem tateFiniteWeilForm_eq_zero_of_tateRationalWeilForm_eq_zero
    (hℓ : (ℓ : k) ≠ 0) (lam : A ⟶ W.dual P) (n : ℕ) (x y : Λ)
    (h : tateRationalWeilForm P W compatibility ℓ hℓ lam (i x) (i y) = 0) :
    tateFiniteWeilForm P W lam (ℓ ^ n)
      (Tate.PrimeAdic.evaluation A Tₖ ℓ n x) (Tate.PrimeAdic.evaluation A Tₖ ℓ n y) = 0 := by
  let b := (twistBasis ℓ hℓ).trans (twistComparison (k := k) ℓ).symm
  have hinj : Function.Injective (TateTwist.toRational Rₖ ℓ) := by
    intro x y heq
    obtain ⟨a, rfl⟩ := b.surjective x
    obtain ⟨c, rfl⟩ := b.surjective y
    rw [← TateTwist.primeTwistTrivialization_algebraMap ℓ b,
      ← TateTwist.primeTwistTrivialization_algebraMap ℓ b] at heq
    exact congrArg b ((IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])
      ((TateTwist.primeTwistTrivialization ℓ b).injective heq))
  let e := (rationalTwistComparison (k := k) ℓ).trans (scalarTwist ℓ hℓ)
  have hw : ratPair lam (i x) (i y) = 0 := e.injective (h.trans e.map_zero.symm)
  rw [primeRationalWeilAlongHomBilinearMap_toRational P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
    W.inverseBundle W.evaluation compatibility Tₖ ℓ lam x y] at hw
  have hz : intPair lam x y = 0 := hinj
    (hw.trans (LinearMap.map_zero (TateTwist.toRational Rₖ ℓ)).symm)
  rw [← evaluation_intPair P W compatibility ℓ lam n x y, hz, map_zero]

omit [Fact ℓ.Prime] in
private theorem tateWeilOrder_isUnit (hℓ : (ℓ : k) ≠ 0) (n : ℕ) :
    IsUnit ((ℓ ^ n : ℕ) : Γ(Sₖ, ⊤)) :=
  Tate.PrimeAdic.primePower_isUnit ℓ (by
    simpa using hℓ.isUnit.map (Scheme.ΓSpecIso (.of k)).inv.hom) n

local notation "Fₖ" => FundamentalGroup sₖ (geometricFiberFinite sₖ)
local notation "intAct" => Tate.PrimeAdic.monodromyMap sₖ (geometricFiberFinite sₖ)
  torsionFiniteEtale A ℓ
local notation "ratAct" => Tate.PrimeAdic.rationalMonodromyMap sₖ (geometricFiberFinite sₖ)
  torsionFiniteEtale A ℓ

section Monodromy

variable (hℓ : (ℓ : k) ≠ 0)

private theorem tateWeilRoot_isFinite (hℓ : (ℓ : k) ≠ 0) (n : ℕ) :
    IsFinite (GroupScheme.mu Sₖ (ℓ ^ n)).X.hom :=
  TateTwist.Geometry.InvertibleOrders.finite _ _ (pow_pos (Fact.out : ℓ.Prime).pos n)
    (tateWeilOrder_isUnit ℓ hℓ n)

private theorem tateWeilRoot_etale (hℓ : (ℓ : k) ≠ 0) (n : ℕ) :
    Etale (GroupScheme.mu Sₖ (ℓ ^ n)).X.hom :=
  TateTwist.Geometry.InvertibleOrders.etale _ _ (pow_pos (Fact.out : ℓ.Prime).pos n)
    (tateWeilOrder_isUnit ℓ hℓ n)

local notation "twistAct" => TateTwist.Geometry.primeTransport ℓ
  (hμfin := tateWeilRoot_isFinite ℓ hℓ) (hμet := tateWeilRoot_etale ℓ hℓ)
local notation "ratTwistAct" => TateTwist.Geometry.rationalPrimeTransport ℓ
  (hμfin := tateWeilRoot_isFinite ℓ hℓ) (hμet := tateWeilRoot_etale ℓ hℓ)

set_option maxHeartbeats 2000000 in
private theorem integralPair_monodromy (lam : A ⟶ W.dual P) (g : Fₖ) (x y : Λ) :
    twistComparison (k := k) ℓ
        (intPair lam (intAct (tateWeilOrder_isUnit ℓ hℓ) g x)
          (intAct (tateWeilOrder_isUnit ℓ hℓ) g y)) =
      twistAct g.asIso (twistComparison (k := k) ℓ (intPair lam x y)) := by
  apply Subtype.ext
  funext n
  let hu := tateWeilOrder_isUnit ℓ hℓ
  let hn : 0 < ℓ ^ n := pow_pos (Fact.out : ℓ.Prime).pos n
  let xₙ := Tate.PrimeAdic.evaluation A Tₖ ℓ n x
  let yₙ := Tate.PrimeAdic.evaluation A Tₖ ℓ n y
  let act := Tate.levelMonodromy sₖ (geometricFiberFinite sₖ) torsionFiniteEtale A
    (ℓ ^ n) hn (hu n) g
  have : IsFinite (GroupScheme.mu Sₖ (ℓ ^ n)).X.hom := tateWeilRoot_isFinite ℓ hℓ n
  have : Etale (GroupScheme.mu Sₖ (ℓ ^ n)).X.hom := tateWeilRoot_etale ℓ hℓ n
  have key := levelTransport_finiteWeilLevelBilinearMap P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
    W.inverseBundle W.evaluation torsionFiniteEtale (ℓ ^ n) hn (hu n) g.asIso xₙ
    (Tate.levelMap Tₖ lam (ℓ ^ n) yₙ)
  erw [Tate.levelTransport_aut torsionFiniteEtale A (ℓ ^ n) hn (hu n) g,
    Tate.levelTransport_aut torsionFiniteEtale (W.dual P) (ℓ ^ n) hn (hu n) g,
    Tate.levelMonodromy_map sₖ (geometricFiberFinite sₖ) torsionFiniteEtale A
      (ℓ ^ n) hn (hu n) lam g yₙ] at key
  let r := (sectionRingEquiv).toRingHom
  change TateTwist.levelMap r (ℓ ^ n)
      (TateTwist.evaluation Rₖ ℓ n
        (intPair lam (intAct hu g x) (intAct hu g y))) =
    TateTwist.Geometry.levelTransport (ℓ ^ n) g.asIso
      (TateTwist.levelMap r (ℓ ^ n)
        (TateTwist.evaluation Rₖ ℓ n (intPair lam x y)))
  rw [evaluation_intPair P W compatibility ℓ lam n,
    evaluation_intPair P W compatibility ℓ lam n]
  change TateTwist.levelMap r (ℓ ^ n)
      (tateFiniteWeilForm P W lam (ℓ ^ n) (act xₙ) (act yₙ)) = _
  exact key.symm

set_option maxHeartbeats 2000000 in
private theorem rationalPair_monodromy (lam : A ⟶ W.dual P) (g : Fₖ) (x y : V) :
    rationalTwistComparison (k := k) ℓ
        (ratPair lam (ratAct (tateWeilOrder_isUnit ℓ hℓ) g x)
          (ratAct (tateWeilOrder_isUnit ℓ hℓ) g y)) =
      ratTwistAct g.asIso (rationalTwistComparison (k := k) ℓ (ratPair lam x y)) := by
  let hu := tateWeilOrder_isUnit ℓ hℓ
  let e := rationalTwistComparison (k := k) ℓ
  let d := ratTwistAct g.asIso
  let f := ratAct hu g
  let pair := ratPair lam
  have heq : (pair.compl₁₂ f f).compr₂ e.toLinearMap = pair.compr₂ (e.trans d).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext (R := ℤ_[ℓ])
    intro a x
    apply TensorProduct.AlgebraTensorModule.ext (R := ℤ_[ℓ])
    intro b y
    change e (ratPair lam (a ⊗ₜ[ℤ_[ℓ]] intAct hu g x) (b ⊗ₜ[ℤ_[ℓ]] intAct hu g y)) =
      d (e (ratPair lam (a ⊗ₜ[ℤ_[ℓ]] x) (b ⊗ₜ[ℤ_[ℓ]] y)))
    rw [primeRationalWeilAlongHomBilinearMap_tmul P.preservation P.composition
        P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual
        W.geometry W.inverseBundle W.evaluation compatibility Tₖ ℓ lam,
      primeRationalWeilAlongHomBilinearMap_tmul P.preservation P.composition
        P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual
        W.geometry W.inverseBundle W.evaluation compatibility Tₖ ℓ lam]
    exact congrArg (fun z => (a * b) ⊗ₜ[ℤ_[ℓ]] z) (integralPair_monodromy P W
      compatibility ℓ hℓ lam g x y)
  exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y

/-- Geometric monodromy is a similitude of the scalar Weil form. -/
theorem tateRationalWeilForm_monodromy_similitude (lam : A ⟶ W.dual P) (g : Fₖ) :
    ∃ c : ℚ_[ℓ], c ≠ 0 ∧ ∀ x y : V,
      tateRationalWeilForm P W compatibility ℓ hℓ lam
          (ratAct (tateWeilOrder_isUnit ℓ hℓ) g x)
          (ratAct (tateWeilOrder_isUnit ℓ hℓ) g y) =
        c * tateRationalWeilForm P W compatibility ℓ hℓ lam x y := by
  let e := scalarTwist ℓ hℓ
  let f := e.symm.trans ((ratTwistAct g.asIso).trans e)
  have hf (a : ℚ_[ℓ]) : f a = f 1 * a := by
    calc
      f a = f (a • (1 : ℚ_[ℓ])) := by rw [smul_eq_mul, mul_one]
      _ = f 1 * a := by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨f 1, fun h => one_ne_zero (f.injective (h.trans f.map_zero.symm)), fun x y => ?_⟩
  change e (rationalTwistComparison (k := k) ℓ (ratPair lam _ _)) =
    f 1 * e (rationalTwistComparison (k := k) ℓ (ratPair lam x y))
  rw [rationalPair_monodromy P W compatibility ℓ hℓ lam g x y, ← hf]
  simp [f]

end Monodromy

end Langlands.AbelianVariety

#print axioms Langlands.AbelianVariety.tateFiniteWeilForm
#print axioms Langlands.AbelianVariety.tateRationalWeilForm
#print axioms Langlands.AbelianVariety.tateRationalWeilForm_properties
#print axioms Langlands.AbelianVariety.evaluation_intPair
#print axioms Langlands.AbelianVariety.tateFiniteWeilForm_eq_zero_of_tateRationalWeilForm_eq_zero
#print axioms Langlands.AbelianVariety.tateWeilOrder_isUnit
#print axioms Langlands.AbelianVariety.tateWeilRoot_isFinite
#print axioms Langlands.AbelianVariety.tateWeilRoot_etale
#print axioms Langlands.AbelianVariety.integralPair_monodromy
#print axioms Langlands.AbelianVariety.rationalPair_monodromy
#print axioms Langlands.AbelianVariety.tateRationalWeilForm_monodromy_similitude
