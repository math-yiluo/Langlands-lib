import Langlands.AbelianScheme.Tate.AdelicPrimeScalars
import Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentability
import Langlands.Shimura.PEL.HarrisKottwitzTameAutomorphismOrder

/-! # Small tame levels act faithfully on geometric refinements -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)
open Langlands.GroupScheme.Tate (Index)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {S : Scheme.{0}} [IsLocallyNoetherian S]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s} {a : HarrisGeometricPoint S}

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "V" => R ⊗[ℚ] A
local notation "G" => TameGroup D p

section Prime

open Global
open GroupScheme.Tate.PrimeComparison

variable (v : PrimeToFinitePlace p)

private abbrev placePrime : ℕ := (Rat.HeightOneSpectrum.primesEquiv v.1).val

private theorem awayPrime_coprime : Nat.Coprime (placePrime v) p := by
  rw [(Rat.HeightOneSpectrum.primesEquiv v.1).property.coprime_iff_not_dvd]
  refine fun hd => v.property ?_
  change Rat.HeightOneSpectrum.natGenerator v.1 ∣ p at hd
  rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff] at hd
  exact (show Rat.IsIntegralClosure.intEquiv (𝓞 ℚ) (p : 𝓞 ℚ) ∈
    v.1.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) ↔ (p : 𝓞 ℚ) ∈ v.1.asIdeal from
      Ideal.apply_mem_of_equiv_iff).mp (by simpa using hd)

private abbrev awayProjection (B : AbelianScheme S) (T : Over S) :=
  Tate.PrimeComparison.rationalAwayToPrime B T (placePrime v) p (awayPrime_coprime v)

private theorem awayProjection_restrict (B : AbelianScheme S) (T : Over S)
    (x : Tate.RationalFull B T) :
    awayProjection v B T (GroupScheme.Tate.rationalRestrictAway B.toGrp T p x) =
      Tate.PrimeComparison.rationalFullToPrime B T (placePrime v) x :=
  LinearMap.congr_fun
    (rationalAwayToPrime_restrictAway B.toGrp T (placePrime v) p (awayPrime_coprime v)) x

private theorem rationalRestrictAway_surjective (B : AbelianScheme S) (T : Over S) :
    Function.Surjective (GroupScheme.Tate.rationalRestrictAway B.toGrp T p) := by
  intro y
  let e := rationalPrimeAwayEquiv B.toGrp T p
  exact ⟨e.symm (0, y), congrArg Prod.snd (e.apply_symm_apply (0, y))⟩

private theorem awayProjection_surjective (B : AbelianScheme S) (T : Over S) :
    Function.Surjective (awayProjection v B T) := by
  intro y
  let e := rationalPrimeAwayEquiv B.toGrp T (placePrime v)
  refine ⟨GroupScheme.Tate.rationalRestrictAway B.toGrp T p (e.symm (y, 0)), ?_⟩
  exact (awayProjection_restrict v B T _).trans (congrArg Prod.fst (e.apply_symm_apply (y, 0)))

private theorem awayProjection_smul (B : AbelianScheme S) (T : Over S)
    (r : R) (y : Tate.RationalAway B T p) :
    awayProjection v B T (Tate.primeToFiniteAdeleAction B T hAway r y) =
      Rat.HeightOneSpectrum.adicCompletion.padicEquiv v.1 (DefiniteForms.primeToEvaluation p v r) •
        awayProjection v B T y := by
  let e := ratFiniteAdelesSplit p (Fact.out : p.Prime).ne_zero
  let b := e.symm (0, r)
  have hb : primeToFiniteRestriction p b = r := congrArg Prod.snd (e.apply_symm_apply (0, r))
  obtain ⟨x, rfl⟩ := rationalRestrictAway_surjective B T y
  rw [← hb, ← GroupScheme.Tate.rationalRestrictAway_finiteAdeleAction B.toGrp T hAway,
    awayProjection_restrict, awayProjection_restrict,
    Tate.PrimeComparison.rationalFullToPrime_finiteAdeleAction]
  rfl

private theorem awayProjection_homMap {B B' : AbelianScheme S} (T : Over S)
    (f : Rationalization.Hom B B') (y : Tate.RationalAway B T p) :
    awayProjection v B' T (Tate.rationalHomMap T (fun k => k.Coprime p) f y) =
      Tate.PrimeAdic.rationalHomMap T (placePrime v) f (awayProjection v B T y) := by
  induction f using TensorProduct.inductionOn with
  | tmul r f =>
    have hf := LinearMap.congr_fun
      (Tate.PrimeComparison.rationalToPrime_map T (fun k => k.Coprime p) (placePrime v)
        (fun k => (awayPrime_coprime v).pow_left k) f) y
    simp only [Tate.rationalHomMap_tmul, Tate.PrimeAdic.rationalHomMap_tmul,
      LinearMap.smul_apply, map_smul]
    exact congrArg (r • ·) hf
  | add f g hf hg =>
    simp only [map_add, LinearMap.add_apply, hf, hg]

private def frameAtPrime (η : X.AwayFrame hAway compatibility a) :
    Global.FiniteCompletion ℚ v.1 ⊗[ℚ] A →ₗ[ℚ]
      Tate.PrimeAdic.Rational X.abelian (Over.mk a.hom) (placePrime v) := by
  let T := Over.mk a.hom
  let := Tate.primeToFiniteAdeleModule X.abelian T hAway
  let := GroupScheme.Tate.primeToFiniteAdeleModule_scalarTower X.abelian.toGrp T hAway
  let ell := (awayProjection v X.abelian T).comp
    ((η.awayLinearEquiv.toLinearMap.restrictScalars ℚ).comp (TensorProduct.mk ℚ R A 1))
  exact TensorProduct.lift
    { toFun := fun c => Rat.HeightOneSpectrum.adicCompletion.padicEquiv v.1 c • ell
      map_add' := fun c d => by rw [map_add, add_smul]
      map_smul' := fun r c => by ext x; simp [map_smul, smul_assoc] }

private theorem frameAtPrime_eval (η : X.AwayFrame hAway compatibility a) (x : V) :
    awayProjection v X.abelian (Over.mk a.hom) (η.1 x) =
      frameAtPrime v η (AlgebraInvolution.changeCoefficients (DefiniteForms.primeToEvaluation p v) x) := by
  let T := Over.mk a.hom
  let := Tate.primeToFiniteAdeleModule X.abelian T hAway
  let e := η.awayLinearEquiv
  change awayProjection v X.abelian T (e x) = _
  induction x using TensorProduct.inductionOn with
  | tmul r b =>
    rw [AlgebraInvolution.changeCoefficients_tmul]
    change awayProjection v X.abelian T (e (r ⊗ₜ[ℚ] b)) =
      Rat.HeightOneSpectrum.adicCompletion.padicEquiv v.1 (DefiniteForms.primeToEvaluation p v r) •
        awayProjection v X.abelian T (e (1 ⊗ₜ[ℚ] b))
    have he := e.map_smul r ((1 : R) ⊗ₜ[ℚ] b)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at he
    rw [he]
    exact awayProjection_smul v X.abelian T r _
  | add x y hx hy => simp only [map_add, hx, hy]

end Prime

variable {W : TameLevel D p}

private theorem awayMap_eq_id_of_small_over_field
    {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {s₀ : Spec (.of Ω) ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {x : WithAwayLevel (Dat := Dat) (P := P) (s := s₀) hAway compatibility W}
    (e : WithAwayLevel.Iso x x) (hW : TameLevelSufficientlySmall D p W) :
    e.tupleIso.awayMap (⟨Ω, 𝟙 _⟩ : HarrisGeometricPoint (Spec (.of Ω))) = LinearMap.id := by
  let a₀ : HarrisGeometricPoint (Spec (.of Ω)) := ⟨Ω, 𝟙 _⟩
  change e.tupleIso.awayMap a₀ = _
  obtain ⟨η, hη⟩ := x.level.represented a₀
  obtain ⟨w, hw⟩ := exists_tameCoordinate e η hη
  have hfin := isOfFinOrder_tameCoordinate e.tupleIso η w.val hw
    (isOfFinOrder_of_tameCoordinate e.tupleIso η w hw)
  obtain ⟨v, hsmall⟩ := hW
  let q := (Rat.HeightOneSpectrum.primesEquiv v.1).val
  have hq := (Rat.HeightOneSpectrum.primesEquiv v.1).property
  let T := Over.mk (𝟙 (Spec (.of Ω)))
  let π := awayProjection v x.tuple.abelian T
  let : FiniteDimensional K A := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  let φ := DefiniteForms.primeToLocalMap D.rationalInvolution p v
  have hwfin : IsOfFinOrder w.val.unop := by
    obtain ⟨k, hk, hpow⟩ := hfin.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, congrArg MulOpposite.unop hpow⟩
  have hwloc : φ w.val.unop = 1 := hsmall w.val w.property (φ.isOfFinOrder hwfin)
  have hwvalue : AlgebraInvolution.changeCoefficients (DefiniteForms.primeToEvaluation p v)
      ((w.val.unop.val.1 : V)) = 1 :=
    congrArg (fun z : D.rationalInvolution.Points (Global.FiniteCompletion ℚ v.1) =>
      (z.val.1 : Global.FiniteCompletion ℚ v.1 ⊗[ℚ] A)) hwloc
  have hπ (y : x.tuple.AwayTate a₀) : π (e.tupleIso.awayMap a₀ y) = π y := by
    obtain ⟨z, rfl⟩ := η.1.surjective y
    rw [hw]
    change awayProjection v x.tuple.abelian (Over.mk a₀.hom)
      (η.1 (z * (w.val.unop.val.1 : V))) =
        awayProjection v x.tuple.abelian (Over.mk a₀.hom) (η.1 z)
    rw [frameAtPrime_eval, frameAtPrime_eval, map_mul, hwvalue, mul_one]
  have hqunit : IsUnit (q : Ω) := by
    have hunit := awayIndex_isUnit s₀ ⟨q, hq.pos, awayPrime_coprime v⟩
    simpa only [map_natCast] using hunit.map (Scheme.ΓSpecIso (.of Ω)).hom.hom
  let f := homPToHom0 p x.tuple.abelian x.tuple.abelian e.tupleIso.iso.hom
  have hf : f = Rationalization.identity x.tuple.abelian := by
    apply Tate.rationalHomMap_prime_injective_of_ne_zero hqunit.ne_zero
    rw [Tate.PrimeAdic.rationalHomMap_identity]
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := awayProjection_surjective v x.tuple.abelian T y
    exact (awayProjection_homMap v T f z).symm.trans (hπ z)
  unfold PrimeToPIso.awayMap
  rw [show homPToHom0 p _ _ e.tupleIso.iso.hom = f from rfl, hf]
  exact Tate.rationalHomMap_identity _ _

/-- At sufficiently small tame level every coarse self-isomorphism acts
as the identity on the actual away Tate module at every geometric point. -/
theorem WithAwayLevel.Iso.awayMap_eq_id_of_small
    {x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W}
    (e : WithAwayLevel.Iso x x) (hW : TameLevelSufficientlySmall D p W)
    (a : HarrisGeometricPoint S) : e.tupleIso.awayMap a = LinearMap.id := by
  let b := a.hom
  let a₀ : HarrisGeometricPoint (Spec (.of a.Ω)) := ⟨a.Ω, 𝟙 _⟩
  have hpoint : a₀.comp b = a := by
    cases a
    simp [a₀, b, HarrisGeometricPoint.comp]
  have hgeo : (e.pullbackOver b rfl).tupleIso.awayMap a₀ = LinearMap.id :=
    awayMap_eq_id_of_small_over_field (e.pullbackOver b rfl) hW
  suffices he : e.tupleIso.awayMap (a₀.comp b) = LinearMap.id by
    exact hpoint ▸ he
  apply LinearMap.ext
  intro y
  have he := congrFun (e.tupleIso.awayMap_pullback (a := a₀) (b := b) (hb := rfl)) y
  change (e.pullbackOver b rfl).tupleIso.awayMap a₀ _ = _ at he
  rw [hgeo, LinearMap.id_apply] at he
  exact (x.tuple.awayTateComparison b rfl a₀).symm.injective he.symm

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
