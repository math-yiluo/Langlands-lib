import Langlands.Shimura.PEL.HarrisKottwitzVirtualIntertwiner
import Langlands.Shimura.PEL.HarrisKottwitzVirtualTateHomProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayConjugator
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateSingleFrameProof
import Langlands.Shimura.PEL.HarrisAwayFrameRestriction
import Batteries.Tactic.OpenPrivate

/-! # Rational comparison by specialization of the away frame -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

open Langlands.Global.PrimeToFiniteAdeleCoordinates Langlands.GroupScheme.Tate.AwayPlace
open Langlands.AbelianScheme.Tate.PrimeAdic Filter
open private evalSurj from Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateSingleFrameProof

section Evaluation

variable {p : ℕ} [Fact p.Prime] {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    {S : Scheme.{0}} (T : Over S) (w : PrimeToFinitePlace p)

omit [Fact p.Prime] in
private theorem eval_scalar_surj : Function.Surjective (padicEval p w) := by
  classical
  intro x
  let z := Pi.single (M := fun i : PrimeToFinitePlace p => ℚ_[placePrime p i]) w x
  have hz : ∀ᶠ i in cofinite, ‖z i‖ ≤ 1 := by
    filter_upwards [eventually_cofinite_ne w] with i hi
    simp only [z, Pi.single_eq_of_ne hi]
    exact (norm_zero (E := ℚ_[placePrime p i])).le.trans zero_le_one
  exact ⟨ofPadicScalar p z hz, (padicEval_ofPadicScalar p z hz w).trans (Pi.single_eq_same _ _)⟩

local notation "Af" => PrimeToFiniteAdeles p
local notation "ev" A:arg => tateEval (A : AbelianScheme S).toGrp T p w

private theorem eval_smul (A : AbelianScheme S) (c : Af) (x : Tate.RationalAway A T p) :
    letI := GroupScheme.Tate.primeToFiniteAdeleModule A.toGrp T hAway
    (ev A) (c • x) = padicEval p w c • (ev A) x :=
  tateEval_primeToFiniteAdeleAction A.toGrp T p (Fact.out : p.Prime).ne_zero hAway w c x

private theorem eval_eq_iff (A : AbelianScheme S) (x y : Tate.RationalAway A T p) :
    letI := GroupScheme.Tate.primeToFiniteAdeleModule A.toGrp T hAway
    (ev A) x = (ev A) y ↔ awayIdempotent p w • x = awayIdempotent p w • y := by
  let := GroupScheme.Tate.primeToFiniteAdeleModule A.toGrp T hAway
  constructor
  · intro hxy
    apply ext_tateEval A.toGrp T p
    intro i
    rw [eval_smul hAway T i, eval_smul hAway T i]
    by_cases hi : i = w
    · subst i
      rw [hxy]
    · rw [padicEval_awayIdempotent_of_ne p hi, zero_smul, zero_smul]
  · intro hxy
    have hh := congrArg (ev A) hxy
    rwa [eval_smul hAway, eval_smul hAway, padicEval_awayIdempotent_self, one_smul, one_smul] at hh

/-- An adelic equivalence descends through evaluation because the coordinate
idempotent detects exactly the equality of values at that place. -/
private theorem eval_equiv (A B : AbelianScheme S) :
    letI := GroupScheme.Tate.primeToFiniteAdeleModule A.toGrp T hAway
    letI := GroupScheme.Tate.primeToFiniteAdeleModule B.toGrp T hAway
    ∀ e : Tate.RationalAway A T p ≃ₗ[Af] Tate.RationalAway B T p,
      ∃ g : Rational A T (placePrime p w) ≃ₗ[ℚ_[placePrime p w]] Rational B T (placePrime p w),
        ∀ x, g ((ev A) x) = (ev B) (e x) := by
  let := GroupScheme.Tate.primeToFiniteAdeleModule A.toGrp T hAway
  let := GroupScheme.Tate.primeToFiniteAdeleModule B.toGrp T hAway
  intro e
  have eqv (x y : Tate.RationalAway A T p) : (ev B) (e x) = (ev B) (e y) ↔ (ev A) x = (ev A) y := by
    rw [eval_eq_iff hAway, eval_eq_iff hAway, ← map_smul, ← map_smul, e.injective.eq_iff]
  choose s hs using evalSurj A T p w
  let g := fun x => (ev B) (e (s x))
  have hg (x) : g ((ev A) x) = (ev B) (e x) := (eqv _ _).mpr (hs _)
  have hinj : Function.Injective g := by
    intro x y hxy
    exact (hs x).symm.trans (((eqv _ _).mp hxy).trans (hs y))
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨z, rfl⟩ := evalSurj B T p w y
    obtain ⟨x, rfl⟩ := e.surjective z
    exact ⟨(ev A) x, hg x⟩
  refine ⟨LinearEquiv.ofBijective (⟨⟨g, ?_⟩, ?_⟩ : Rational A T (placePrime p w) →ₗ[ℚ_[placePrime p w]]
    Rational B T (placePrime p w)) ⟨hinj, hsurj⟩, hg⟩
  · intro x y
    obtain ⟨x, rfl⟩ := evalSurj A T p w x
    obtain ⟨y, rfl⟩ := evalSurj A T p w y
    change g _ = g _ + g _
    rw [← _root_.map_add, hg, hg, hg, _root_.map_add, _root_.map_add]
  · intro c x
    obtain ⟨c, rfl⟩ := eval_scalar_surj w c
    obtain ⟨x, rfl⟩ := evalSurj A T p w x
    change g _ = padicEval p w c • g _
    rw [← eval_smul hAway, hg, hg, map_smul, eval_smul hAway]

end Evaluation

variable
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}

local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "Af" => PrimeToFiniteAdeles p

omit [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem lift_away_equiv (X Y : VirtualDatum C P v r) :
    letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp pt hAway
    letI := GroupScheme.Tate.primeToFiniteAdeleModule Y.abelian.toGrp pt hAway
    let act := fun (W : VirtualDatum C P v r) (f : End0 W.abelian) =>
      Tate.rationalHomMap pt (fun m => m.Coprime p) f.asHom
    ∀ e : Tate.RationalAway X.abelian pt p ≃ₗ[Af] Tate.RationalAway Y.abelian pt p,
    (∀ x, e (act X X.frobenius x) = act Y Y.frobenius (e x)) →
    (∀ a x, e (act X (X.action a) x) = act Y (Y.action a) (e x)) →
    ∃ e : Rationalization.of X.abelian ≅ Rationalization.of Y.abelian, X.Intertwines Y e.hom := by
  intro act e hf ha
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (p + 1)
  let w := (placeAwayPrimeEquiv p).symm ⟨⟨q, hprime⟩, (Nat.coprime_primes hprime Fact.out).mpr (by omega)⟩
  have hne := (Nat.coprime_primes (placePrime p w).property Fact.out).mp (coprime_placePrime p w)
  obtain ⟨g, hg⟩ := eval_equiv hAway pt w X.abelian Y.abelian e
  have lift (a : End0 X.abelian) (b : End0 Y.abelian)
      (hcomm : ∀ x, e (act X a x) = act Y b (e x)) :
      ∀ x, g (rationalEndAction pt (placePrime p w) X.abelian a x) =
        rationalEndAction pt (placePrime p w) Y.abelian b (g x) := by
    intro x
    obtain ⟨z, rfl⟩ := evalSurj X.abelian pt p w x
    rw [rationalEndAction_apply, rationalEndAction_apply, ← Tate.AwayPlace.tateEval_homMap,
      hg, hg, ← Tate.AwayPlace.tateEval_homMap]
    exact congrArg (tateEval Y.abelian.toGrp pt p w) (hcomm z)
  exact X.exists_intertwiner_of_tate Y (placePrime p w) hne g (lift _ _ hf) (fun a => lift _ _ (ha a))

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] [Fact p.Prime] in
/-- Choose the orientation of a conjugator appropriate to a right action. -/
theorem right_conjugator {γ δ : D.rationalInvolution.PrimeToPoints p} (hc : IsConj γ δ) :
    ∃ u : D.rationalInvolution.PrimeToPoints p,
      (u.val.1 : Af ⊗[ℚ] A) * (δ.val.1 : Af ⊗[ℚ] A) = (γ.val.1 : Af ⊗[ℚ] A) * (u.val.1 : Af ⊗[ℚ] A) := by
  obtain ⟨u, hu⟩ := isConj_iff.mp hc.symm
  exact ⟨u, congrArg (fun t : D.rationalInvolution.PrimeToPoints p => (t.val.1 : Af ⊗[ℚ] A))
    ((eq_mul_inv_iff_mul_eq).mp hu.symm).symm⟩

/-- A regular reference is isomorphic, before comparing polarizations, to
any virtual datum with the same framed away action up to conjugacy. -/
theorem VirtualReference.exists_intertwiner
    {M : Type} [Field M] [Algebra ℚ M] (t : KottwitzTriple D p M)
    (Z : VirtualReference C P v r hAway t.rational) (Y : VirtualDatum C P v r) :
    VirtualReferenceIntertwinerStatement t Z Y := by
  intro hr hm δ hc hY
  let := GroupScheme.Tate.primeToFiniteAdeleModule Z.X.abelian.toGrp pt hAway
  let := GroupScheme.Tate.primeToFiniteAdeleModule Y.abelian.toGrp pt hAway
  obtain ⟨ξ, hξa, hξf, _⟩ := Z.tate_match t hr hm
  obtain ⟨η, hηa, hηf⟩ := hY
  obtain ⟨u, hu⟩ := right_conjugator hc
  let e := ξ.symm.trans ((u.val.1.mulRightLinearEquiv Af).trans η)
  have he (x) : e (ξ x) = η (x * (u.val.1 : Af ⊗[ℚ] A)) := by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Units.mulRightLinearEquiv_apply]
  apply lift_away_equiv (hAway := hAway) Z.X Y e
  · intro z
    obtain ⟨x, rfl⟩ := ξ.surjective z
    rw [hξf, he, he, hηf, mul_assoc, mul_assoc, hu]
  · intro a z
    obtain ⟨x, rfl⟩ := ξ.surjective z
    rw [hξa, he, he, hηa, mul_assoc]

end Langlands.Shimura.PEL.KottwitzPointCount
