import Langlands.AbelianScheme.Tate.PrimeScalarReflection
import Langlands.Shimura.PEL.HarrisKottwitzGenericPolarizedIso

/-! # Reflection of prime-local isomorphisms of Harris tuples -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

universe u

variable {S : Scheme.{u}} (p : ℕ) [Fact p.Prime] {X Y : AbelianScheme S}

private theorem isPrimeToPQuasiIsogeny_dualP (P : Prerequisites.{u})
    (WX : DualWitness X) (WY : DualWitness Y) (f : HomP p X Y)
    (hf : IsPrimeToPQuasiIsogeny p f) : IsPrimeToPQuasiIsogeny p (WX.dualP P p WY f) := by
  apply IsPrimeToPQuasiIsogeny.of_compP (g := WY.dualP P p WX hf.invP)
  · rw [← DualWitness.dualP_compP, hf.invP_compP, DualWitness.dualP_idP]
  · rw [← DualWitness.dualP_compP, hf.compP_invP, DualWitness.dualP_idP]

variable (T : Over S)

local notation "V" => Tate.PrimeAdic.Rational X T p
local notation "Λ" => GroupScheme.Tate.PrimeAdic.integralImage X.toGrp T p

private def localScalarOfMultiple [Nontrivial V] [Submodule.IsLattice ℚ_[p] Λ]
    (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
    (μ lam : HomP p X Y) (hμ : IsPrimeToPQuasiIsogeny p μ) (hlam : IsPrimeToPQuasiIsogeny p lam)
    (q : ℚˣ) (hq : homPToHom0 p X Y μ = (q : ℚ) • homPToHom0 p X Y lam) :
    {v : (PrimeLocalIntegers p)ˣ // μ = (v : PrimeLocalIntegers p) • lam} := by
  let f : HomP p X X := compP p X Y X μ hlam.invP
  have hf : IsPrimeToPQuasiIsogeny p f := by
    change IsIso (C := PrimeToPCategory p S) (μ ≫ hlam.invP)
    let : IsIso (C := PrimeToPCategory p S) μ := hμ
    let : IsIso (C := PrimeToPCategory p S) lam := hlam
    have : IsIso (C := PrimeToPCategory p S) hlam.invP := by
      change IsIso (C := PrimeToPCategory p S) (inv lam)
      infer_instance
    exact IsIso.comp_isIso
  have he : homPToHom0 p X X f = (q : ℚ) • id0 X := by
    change homPToHom0 p X X (compP p X Y X μ hlam.invP) = _
    rw [homPToHom0_compP, hq, map_smul, LinearMap.smul_apply, ← homPToHom0_compP,
      hlam.compP_invP, homPToHom0_idP]
  let v := Tate.PrimeAdic.localUnitOfRationalScalar p T q f hf he
  refine ⟨v.1, homPToHom0_injective p hu X Y ?_⟩
  rw [homPToHom0_smul, v.2, hq]

end Langlands.AbelianScheme.PolarizedFiniteLevel

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel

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
    {X Y : HarrisKottwitzPrimeLocalTuple Dat P b} (T : Over S)

local notation "BX" => X.abelian
local notation "BY" => Y.abelian
local notation "WX" => X.dualWitness
local notation "WY" => Y.dualWitness
local notation "DX" => (WX).dual P
local notation "DY" => (WY).dual P
local notation "V" => Tate.PrimeAdic.Rational BX T p
local notation "Λ" => GroupScheme.Tate.PrimeAdic.integralImage (BX).toGrp T p

set_option maxHeartbeats 850000 in
/-- A localized abelian-scheme isomorphism whose rationalization intertwines
the full algebra action and pulls back the localized polarization up to a
rational scalar is an isomorphism of tuples. -/
def primeToPIsoOfRationalCompatibilities [Nontrivial V] [Submodule.IsLattice ℚ_[p] Λ]
    (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
    (f : (CoefficientExtension.of BX : PrimeToPCategory p S) ≅ CoefficientExtension.of BY)
    (e : RationalAlgebraAction.of BX X.rationalAction ≅ RationalAlgebraAction.of BY Y.rationalAction)
    (hf : homPToHom0 p BX BY f.hom = (RationalAlgebraAction.underlyingIso e).hom)
    (q : ℚˣ) (hq : homPToHom0 p BX DX ((WX).pullbackP P p WY f.hom Y.polarization) =
      (q : ℚ) • homPToHom0 p BX DX X.polarization) : PrimeToPIso X Y := by
  let μ : HomP p BX DX := (WX).pullbackP P p WY f.hom Y.polarization
  have hμ : IsPrimeToPQuasiIsogeny p μ := by
    have he : IsPrimeToPQuasiIsogeny p f.hom := inferInstance
    change IsIso (C := PrimeToPCategory p S)
      ((f.hom ≫ Y.polarization) ≫ (WX).dualP P p WY f.hom)
    exact IsIso.comp_isIso'
      (IsIso.comp_isIso' he Y.isPolarization.isPrimeToPQuasiIsogeny)
      (isPrimeToPQuasiIsogeny_dualP p P WX WY f.hom he)
  let v := localScalarOfMultiple p T hu μ X.polarization hμ
    X.isPolarization.isPrimeToPQuasiIsogeny q hq
  refine ⟨f, ?_, v.1, v.2⟩
  intro x
  apply homPToHom0_injective p hu BX BY
  change homPToHom0 p BX BY (compP p BX BX BY (X.action x).asHom f.hom) =
    homPToHom0 p BX BY (compP p BX BY BY f.hom (Y.action x).asHom)
  have hx : (X.rationalAction (x : A)).asHom =
      homPToHom0 p BX BX (X.action x).asHom :=
    congrArg (fun z : End0 BX => z.asHom) (X.rationalAction_order x)
  have hy : (Y.rationalAction (x : A)).asHom =
      homPToHom0 p BY BY (Y.action x).asHom :=
    congrArg (fun z : End0 BY => z.asHom) (Y.rationalAction_order x)
  rw [homPToHom0_compP, homPToHom0_compP, hf, ← hx, ← hy]
  exact RationalAlgebraAction.intertwines e.hom (x : A)

local notation "pull₀" => rationalDualPullbackHom0 P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability (WX).hasDual (WY).hasDual
  (WX).geometry (WY).geometry (WX).inverseBundle (WX).evaluation (WY).inverseBundle
  (WY).evaluation ((WX).additivity P WY)

set_option maxHeartbeats 850000 in
/-- The polarization compatibility may be supplied on the rationalizations
of any two actual polarization numerators. -/
def primeToPIsoOfNumeratorCompatibilities [Nontrivial V] [Submodule.IsLattice ℚ_[p] Λ]
    (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
    (f : (CoefficientExtension.of BX : PrimeToPCategory p S) ≅ CoefficientExtension.of BY)
    (e : RationalAlgebraAction.of BX X.rationalAction ≅ RationalAlgebraAction.of BY Y.rationalAction)
    (hf : homPToHom0 p BX BY f.hom = (RationalAlgebraAction.underlyingIso e).hom)
    (u : PolarizationNumerator X) (v : PolarizationNumerator Y)
    (q : ℚˣ) (hq : pull₀ (RationalAlgebraAction.underlyingIso e).hom
      (Langlands.Rationalization.ofHom v.numerator) =
        (q : ℚ) • Langlands.Rationalization.ofHom u.numerator) : PrimeToPIso X Y := by
  have hu₀ : (u.denominator : ℚ) ≠ 0 := by exact_mod_cast u.denominator_pos.ne'
  have hv₀ : (v.denominator : ℚ) ≠ 0 := by exact_mod_cast v.denominator_pos.ne'
  let r := (Units.mk0 (v.denominator : ℚ) hv₀)⁻¹ * q * Units.mk0 (u.denominator : ℚ) hu₀
  apply primeToPIsoOfRationalCompatibilities T hu f e hf r
  let left : Hom0 BX DX := homPToHom0 p BX DX ((WX).pullbackP P p WY f.hom Y.polarization)
  let right : Hom0 BX DX := homPToHom0 p BX DX X.polarization
  have h : (v.denominator : ℚ) • left = (q : ℚ) • ((u.denominator : ℚ) • right) := by
    change (v.denominator : ℚ) • homPToHom0 p BX DX
      ((WX).pullbackP P p WY f.hom Y.polarization) = _
    rw [← map_natCast (PrimeLocalIntegers.toRat p) v.denominator, ← homPToHom0_smul,
      ← DualWitness.pullbackP_smul, v.numerator_eq, DualWitness.homPToHom0_pullbackP,
      homPToHom0_homToHomP, hf]
    exact hq.trans (congrArg ((q : ℚ) • ·) u.rational_eq)
  change left = (r : ℚ) • right
  calc
    left = (v.denominator : ℚ)⁻¹ • ((v.denominator : ℚ) • left) := by
      rw [smul_smul, inv_mul_cancel₀ hv₀, one_smul]
    _ = (r : ℚ) • right := by
      rw [h, smul_smul, smul_smul]
      rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
