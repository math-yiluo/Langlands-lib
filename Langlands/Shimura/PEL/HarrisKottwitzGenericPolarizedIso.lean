import Langlands.Shimura.PEL.HarrisKottwitzGenericPolarizedAction
import Langlands.AbelianScheme.Tate.WeilHom0PullbackCoherence

/-! # Rationalization of prime-to-`p` isomorphisms of Harris tuples -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField _root_.Algebra
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

universe u

variable {S : Scheme.{u}} {A B : AbelianScheme S} (P : Prerequisites.{u})
    (p : ℕ) [Fact p.Prime] (WA : DualWitness A) (WB : DualWitness B)

/-- Localized dual pullback maps to the rational dual pullback. -/
theorem DualWitness.homPToHom0_pullbackP (f : HomP p A B) (lam : HomP p B (WB.dual P)) :
    homPToHom0 p A (WA.dual P) (WA.pullbackP P p WB f lam) =
      rationalDualPullbackHom0 P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability WA.hasDual WB.hasDual
        WA.geometry WB.geometry WA.inverseBundle WA.evaluation WB.inverseBundle WB.evaluation
        (WA.additivity P WB) (homPToHom0 p A B f) (homPToHom0 p B (WB.dual P) lam) := by
  simp only [DualWitness.pullbackP, rationalDualPullbackHom0, homPToHom0_compP,
    DualWitness.homPToHom0_dualP]
  rfl

end Langlands.AbelianScheme.PolarizedFiniteLevel

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {S : Scheme.{0}} {P : Prerequisites.{0}} {b : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {X Y : HarrisKottwitzPrimeLocalTuple Dat P b} (e : PrimeToPIso X Y)

local notation "BX" => X.abelian
local notation "BY" => Y.abelian
local notation "WX" => X.dualWitness
local notation "WY" => Y.dualWitness
local notation "DX" => (WX).dual P
local notation "DY" => (WY).dual P
local notation "ρX" => X.rationalAction
local notation "ρY" => Y.rationalAction
local notation "f₀" => homPToHom0 p BX BY e.iso.hom
local notation "λX" => homPToHom0 p BX DX X.polarization
local notation "λY" => homPToHom0 p BY DY Y.polarization

/-- Rationalization of the isomorphism intertwines the action of the whole algebra. -/
def PrimeToPIso.toRationalActionIso :
    RationalAlgebraAction.of BX ρX ≅ RationalAlgebraAction.of BY ρY := by
  refine RationalAlgebraAction.isoMk ((primeToPRationalization p S).mapIso e.iso) ?_
  let αX := CategoryTheory.End.linearEquiv.toLinearMap.comp (ρX).toLinearMap
  let αY := CategoryTheory.End.linearEquiv.toLinearMap.comp (ρY).toLinearMap
  let lhs : A →ₗ[ℚ] Hom0 BX BY := ((comp0 BX BX BY).flip f₀).comp αX
  let rhs : A →ₗ[ℚ] Hom0 BX BY := (comp0 BX BY BY f₀).comp αY
  have heq : lhs = rhs := by
    apply Dat.ratBasis.ext
    intro k
    rw [Dat.ratBasis_apply]
    let a := Dat.basis k
    change comp0 BX BX BY (ρX (a : A)).asHom f₀ = comp0 BX BY BY f₀ (ρY (a : A)).asHom
    rw [X.rationalAction_order a, Y.rationalAction_order a]
    have h := congrArg (homPToHom0 p BX BY) (e.intertwines a)
    change homPToHom0 p BX BY (compP p BX BX BY (X.action a).asHom e.iso.hom) =
      homPToHom0 p BX BY (compP p BX BY BY e.iso.hom (Y.action a).asHom) at h
    rw [homPToHom0_compP, homPToHom0_compP] at h
    exact h
  intro a
  exact DFunLike.congr_fun heq a

/-- The underlying rational homomorphism is the image of the localized one. -/
@[simp]
theorem PrimeToPIso.toRationalActionIso_hom0 :
    (RationalAlgebraAction.underlyingIso e.toRationalActionIso).hom = f₀ := rfl

variable (u : PolarizationNumerator X) (v : PolarizationNumerator Y)

/-- The scalar on the actual numerators includes the ratio of their denominators. -/
def PrimeToPIso.rationalNumeratorScalar : ℚˣ :=
  Units.mk0 (v.denominator : ℚ) (by exact_mod_cast v.denominator_pos.ne') *
    Units.map (toRat p).toMonoidHom e.scalar *
    (Units.mk0 (u.denominator : ℚ) (by exact_mod_cast u.denominator_pos.ne'))⁻¹

local notation "q" => e.rationalNumeratorScalar u v
local notation "pull₀" => rationalDualPullbackHom0 P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability (WX).hasDual (WY).hasDual
  (WX).geometry (WY).geometry (WX).inverseBundle (WX).evaluation (WY).inverseBundle
  (WY).evaluation ((WX).additivity P WY)

/-- Pulling back the genuine target numerator gives the indicated rational multiple of
the genuine source numerator. -/
theorem PrimeToPIso.rationalNumerator_pullback :
    pull₀ (RationalAlgebraAction.underlyingIso e.toRationalActionIso).hom
      (Langlands.Rationalization.ofHom v.numerator) =
      (q : ℚ) • Langlands.Rationalization.ofHom u.numerator := by
  have he := congrArg (homPToHom0 p BX DX) e.polarization_eq
  rw [DualWitness.homPToHom0_pullbackP, homPToHom0_smul] at he
  change pull₀ f₀ λY = toRat p (e.scalar : PrimeLocalIntegers p) • λX at he
  calc
    pull₀ (RationalAlgebraAction.underlyingIso e.toRationalActionIso).hom
        (Langlands.Rationalization.ofHom v.numerator) =
        pull₀ f₀ ((v.denominator : ℚ) • λY) :=
      congrArg (pull₀ f₀) v.rational_eq
    _ = (v.denominator : ℚ) • pull₀ f₀ λY :=
      rationalDualPullbackHom0_smul P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability (WX).hasDual (WY).hasDual
        (WX).geometry (WY).geometry (WX).inverseBundle (WX).evaluation (WY).inverseBundle
        (WY).evaluation ((WX).additivity P WY) f₀ _ λY
    _ = (q : ℚ) • ((u.denominator : ℚ) • λX) := by
      rw [he, smul_smul, smul_smul]
      congr 1
      change (v.denominator : ℚ) * toRat p (e.scalar : PrimeLocalIntegers p) =
        (v.denominator : ℚ) * toRat p (e.scalar : PrimeLocalIntegers p) *
          (u.denominator : ℚ)⁻¹ * (u.denominator : ℚ)
      rw [mul_assoc, inv_mul_cancel₀ (by exact_mod_cast u.denominator_pos.ne'), mul_one]
    _ = (q : ℚ) • Langlands.Rationalization.ofHom u.numerator :=
      congrArg ((q : ℚ) • ·) u.rational_eq.symm

/-- The numerator equation is the actual multiplier relation used in rational level
transport. -/
theorem PrimeToPIso.toGenericPolarizedAction_multiple [IsCMField K]
    (s : S ⟶ Spec (.of K)) (hS : Nonempty S)
    (additivity : HarrisPolarizedWeilLevel.PositivePairAdditivity D C P.preservation
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      P.square P.universality (S := S)) :
    letI := HarrisPolarizedWeilLevel.auxiliaryStarRing D C
    PolarizedWeilLevel.Multiple P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality additivity
      (X.toGenericPolarizedAction s hS u) (Y.toGenericPolarizedAction s hS v)
      q e.toRationalActionIso :=
  e.rationalNumerator_pullback u v

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
