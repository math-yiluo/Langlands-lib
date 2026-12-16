import Langlands.Shimura.PEL.HarrisKottwitzMarkingFrames
import Langlands.Shimura.PEL.HarrisKottwitzOrbitRepresentatives

/-! # Marked away levels for a Harris Hecke correspondence -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

private local instance {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {v : FinitePlacesAbove K (rationalPrimePlace p)} :
    QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of (LocalResidueClosure v.1))))

/-- Recover the marked orbit at the source level from the away coordinate of
an admissible pair. Virtual Frobenius carries its second image to its first. -/
def MarkedAwayLevelStatement {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {γ : D.rationalInvolution.PrimeToPoints p}
    {Z : VirtualDatum C P v r}
    (away : Z.AwayComparison hAway compatibility γ)
    (X : HarrisKottwitzPrimeLocalTuple Dat P (traitGeometricBase v).obj.hom)
    (e : Rationalization.of X.abelian ≅ Rationalization.of Z.abelian) (q : ℚˣ)
    (π : End0 X.abelian) (U : TameLevel D p) (g x : D.rationalInvolution.PrimeToPoints p) : Prop :=
  let g₀ := MulOpposite.op g⁻¹
  let W := CompactOpenLevel.heckeLevel U U g₀
  let a := CompactOpenLevel.heckeLeft U U g₀
  let b := CompactOpenLevel.heckeRight U U g₀
  let c := traitAwayPoint v
  let pt := Over.mk c.hom
  comp0 _ _ _ π.asHom e.hom = comp0 _ _ _ e.hom Z.frobenius.asHom →
  (∀ d, comp0 _ _ _ (X.rationalAction d).asHom e.hom =
    comp0 _ _ _ e.hom (Z.action d).asHom) →
  X.dualWitness.rationalPullback P Z.dualWitness e.hom Z.polarization =
    (q : ℚ) • homPToHom0 p _ _ X.polarization →
  HeckeFixedAt U.inverseOpposite g₀.unop⁻¹ γ x →
  ∃ level : X.AwayLevel hAway compatibility W,
    TameOrbit.postcomp (Tate.rationalHomMap pt (fun m => m.Coprime p) e.hom) (level.orbit c) =
      TameOrbit.mk W (fun u => away.η (u * ((x⁻¹).val.1 : PrimeToFiniteAdeles p ⊗[ℚ] A))) ∧
    TameOrbit.postcomp (Tate.rationalHomMap pt (fun m => m.Coprime p) π.asHom)
      (TameOrbit.translate b (level.orbit c)) = TameOrbit.translate a (level.orbit c)

end Langlands.Shimura.PEL.KottwitzPointCount
