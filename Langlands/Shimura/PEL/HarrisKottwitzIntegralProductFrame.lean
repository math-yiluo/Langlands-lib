import Langlands.Shimura.PEL.HarrisKottwitzIntegralPrimeFrame
import Langlands.Shimura.PEL.HarrisKottwitzFullFrameOrbit
import Langlands.AbelianScheme.Tate.TwistAwayRationalScalars

/-!
# A product-level frame with prescribed integral local data
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Shimura.PEL HarrisTaylorCMWeilLevel

variable {p : ℕ} [Fact p.Prime] {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {X₀ : AbelianScheme S} (W₀ : DualWitness X₀)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0}) (T₀ : Over S)
    {A : Type} [Ring A] [Algebra ℚ A] (i₀ : A →ₐ[ℚ] End0 X₀) (ψ₀ : LinearMap.BilinForm ℚ A)

local notation "R" => PrimeToFiniteAdeles p
local notation "AwayAt" => fun lam => AwayWeilHom0Frame p hAway P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  W₀.hasDual W₀.geometry W₀.inverseBundle W₀.evaluation compatibility T₀ lam A i₀ A ψ₀

/-- Multiplying the rational polarization by a nonzero rational scalar changes the twist
trivialization of an away frame by the same scalar. -/
def rescaleAwayWeilFrame {lam : Hom0 X₀ (W₀.dual P)} (q : ℚˣ) (f : AwayAt lam) :
    AwayAt ((q : ℚ) • lam) := by
  letI := scalarExtensionAlgebraModule A A R
  letI := Tate.primeToFiniteAdeleAlgebraModule X₀ T₀ hAway i₀
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X₀.toGrp T₀ hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ(T₀.left, ⊤) hAway
  refine ⟨f.1, ?_⟩
  obtain ⟨t, ht⟩ := f.2
  let u := Units.map (algebraMap ℚ R).toMonoidHom q
  refine ⟨(LinearEquiv.smulOfUnit u).trans t, ?_⟩
  intro x y
  let k := (ψ₀.baseChange R) x y
  have hr := rationalWeilAlongHom0BilinearMap_smul P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability W₀.hasDual W₀.geometry
    W₀.inverseBundle W₀.evaluation compatibility T₀ (q : ℚ) lam (fun m => m.Coprime p)
    (f.1 x) (f.1 y)
  have hs : (q : ℚ) • t k = t ((u : R) • k) := by
    rw [t.map_smul]
    exact (TateTwist.Divisibility.primeToFiniteAdeleAction_diagonal Γ(T₀.left, ⊤) hAway _ _).symm
  exact hr.trans ((congrArg (fun z => (q : ℚ) • z) (ht x y)).trans hs)

variable {E K : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {b : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (s : S ⟶ Spec (.of K))
    (X : HarrisKottwitzPrimeLocalTuple Dat P b) (u : PolarizationNumerator X)
    (a : HarrisGeometricPoint S)

local notation "B" => X.abelian
local notation "W" => X.dualWitness
local notation "i" => X.rationalAction
local notation "T" => Over.mk a.hom
local notation "ψ" => D.harrisHodgePELForm C
local notation "μ₀" => Langlands.Rationalization.ofHom u.numerator
local notation "λ₀" => homPToHom0 p B ((W).dual P) X.polarization
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
  (W).inverseBundle (W).evaluation compatibility u.numerator h i A ψ a.hom
local notation "localData" => fullFrameLocalData D C p hAway P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
  (W).inverseBundle (W).evaluation compatibility T μ₀ i Dat
local notation "factors" => splitWeilHom0Frame p hAway P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
  (W).inverseBundle (W).evaluation compatibility T μ₀ A i A ψ
local notation "splitSource" => adelicTensorPrimeAwayEquiv p A
local notation "splitTate" => GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv (B).toGrp T p
local notation "Λ" => GroupScheme.Tate.PrimeAdic.integralImage (B).toGrp T p

omit [QuasiSeparatedSpace S] [IsTotallyComplex K] [IsCMField K] in
private theorem geometricPoint_charZero (s : S ⟶ Spec (.of K)) : CharZero a.Ω := by
  let r : K →+* a.Ω := ((Scheme.ΓSpecIso (.of K)).inv ≫ (a.hom ≫ s).appTop ≫
    (Scheme.ΓSpecIso (.of a.Ω)).hom).hom
  exact charZero_of_injective_ringHom r.injective

private def numeratorAwayFrame (f : X.AwayFrame hAway compatibility a) :
    AwayWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability (W).hasDual (W).geometry (W).inverseBundle
      (W).evaluation compatibility T μ₀ A i A ψ := by
  letI := scalarExtensionAlgebraModule A A R
  letI := Tate.primeToFiniteAdeleAlgebraModule B T hAway i
  letI := GroupScheme.Tate.primeToFiniteAdeleModule (B).toGrp T hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk a.hom).left, ⊤) hAway
  let q := Units.mk0 (u.denominator : ℚ) (Nat.cast_ne_zero.mpr u.denominator_pos.ne')
  let e := rescaleAwayWeilFrame hAway (P := P) W compatibility T i ψ q f
  refine ⟨f.1, ?_⟩
  have hl : μ₀ = (q : ℚ) • λ₀ := u.rational_eq
  let c (l : Hom0 B ((W).dual P)) : Prop :=
    FormCompatible ((ψ).baseChange R) (awayAdelicWeilAlongHom0BilinearMap P.preservation
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability (W).hasDual
      (W).geometry (W).inverseBundle (W).evaluation compatibility T l hAway) f.1
  exact (congrArg c hl).mpr e.2

omit [IsCMField K] in
private theorem numeratorAwayFrame_apply (f : X.AwayFrame hAway compatibility a) (x : R ⊗[ℚ] A) :
    (numeratorAwayFrame hAway compatibility X u a f).1 x = f.1 x := rfl

include Kp s in
set_option maxHeartbeats 850000 in
/-- The marked prime frame and a representative of the away orbit combine
to a full rational frame of the polarization numerator. -/
def integralProductFrame (f : X.AwayFrame hAway compatibility a) : F := by
  letI := geometricPoint_charZero a s
  exact assembleWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry (W).inverseBundle
    (W).evaluation compatibility T μ₀ A i A ψ (X.integralPrimeFrame u compatibility a.hom Kp s).1
    (numeratorAwayFrame hAway compatibility X u a f)

omit [IsCMField K] in
set_option maxHeartbeats 850000 in
/-- The product-level orbit of the assembled frame records the actual
prime lattice and the prescribed away orbit. -/
theorem integralProductFrame_localData (U : TameLevel D p) (f : X.AwayFrame hAway compatibility a) :
    localData U (integralProductFrame hAway compatibility Kp s X u a f) =
      ((Λ : Set (Tate.PrimeAdic.Rational B T p)), TameOrbit.mk U (fun x => f.1 x)) := by
  let := geometricPoint_charZero a s
  let fₚ := X.integralPrimeFrame u compatibility a.hom Kp s
  let fAway := numeratorAwayFrame hAway compatibility X u a f
  let e := integralProductFrame hAway compatibility Kp s X u a f
  have he (z : Af ⊗[ℚ] A) :
      splitTate (e.1 z) = (fₚ.1.1 (splitSource z).1, fAway.1 (splitSource z).2) :=
    rationalPrimeAwayEquiv_assembleWeilHom0Frame p hAway P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability (W).hasDual
      (W).geometry (W).inverseBundle (W).evaluation compatibility T μ₀ A i A ψ fₚ.1 fAway z
  have hsplit (z : Af ⊗[ℚ] A) := ((factors e).property z).trans (he z)
  have hp (x : ℚ_[p] ⊗[ℚ] A) : (factors e).1.1.1 x = fₚ.1.1 x := by
    have h := congrArg Prod.fst (hsplit ((splitSource).symm (x, 0)))
    simpa only [LinearEquiv.apply_symm_apply] using h
  have ha (x : R ⊗[ℚ] A) : (factors e).1.2.1 x = f.1 x := by
    have h := congrArg Prod.snd (hsplit ((splitSource).symm (0, x)))
    exact (by simpa only [LinearEquiv.apply_symm_apply] using h :
      (factors e).1.2.1 x = fAway.1 x).trans
      (numeratorAwayFrame_apply hAway compatibility X u a f x)
  change ((fun x => (factors e).1.1.1 x) '' (Dat.lattice : Set _),
    TameOrbit.mk U (fun x => (factors e).1.2.1 x)) = _
  rw [funext hp, funext ha, ← coe_primeFrameLattice, fₚ.property]

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
