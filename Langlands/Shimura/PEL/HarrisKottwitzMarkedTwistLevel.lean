import Langlands.Shimura.PEL.HarrisKottwitzMarkedTwistIso
import Langlands.Shimura.PEL.HarrisKottwitzTraitFrobeniusLevel
import Langlands.Shimura.PEL.HarrisKottwitzMarkedAwayLevelProof

/-! # The marked arithmetic twist at the two translated away levels -/
open Langlands.AlgebraicGeometry.FiniteEtale
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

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
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}

open HarrisKottwitzPrimeLocalTuple
open KottwitzGlobal KottwitzDual KottwitzUnramified CrystalPeriod VirtualDatum
open scoped KottwitzLocal
open private FixedTuple.traitGeometricResidueChar FixedTuple.traitGeometricSpectrumChar
  FixedTuple.traitFrobenius_eq_prime_iterate from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

variable {v : FinitePlacesAbove K (rationalPrimePlace p)} {m : ℕ}
local notation "κ" => LocalResidueClosure v.1
local notation "Sκ" => Spec (CommRingCat.of κ)
local notation "r" => FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * m
local notation "φ" => (traitGeometricFrobenius v m).hom.left
local notation "hc" => FixedTuple.traitGeometricSpectrumChar (v := v)
local notation "hφ" => FixedTuple.traitFrobenius_eq_prime_iterate (v := v) m

open private FixedTuple.levelIsoOfOrbitAt from Langlands.Shimura.PEL.HarrisKottwitzTraitFrobeniusLevel
namespace MarkedTuple
private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace Sκ)

variable {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {Z₀ : VirtualDatum C P v (FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * m)}
    (x : MarkedTuple v m Dat Z₀)
local notation "hσ" => Over.w (traitGeometricFrobenius v m).hom
local notation "X" => x.tuple
local notation "B" => x.tuple.abelian
variable {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {V : TameLevel D p}
local notation "c" => traitAwayPoint v
local notation "S" => (traitGeometricBase v).obj.left
local notation "O" => (fun l : ℕ => l.Coprime p)
local notation "F" => relativeFrobenius Fact.out hc (r) hφ (B)
local notation "f" => Tate.rationalMap (Over.mk (c).hom) O (F)
local notation "π" => rationalEndConj x.iso Z₀.frobenius
local notation "act" => Tate.rationalHomMap (Over.mk (c).hom) O

private theorem traitRelativeFrobenius_orbit_pullback (η : (X).AwayLevel hAway compatibility V) :
    TameOrbit.postcomp f (η.orbit c) = (η.pullbackOver φ hσ).orbit c := by
  let i : (S) ≅ (S) := Scheme.Spec.mapIso (traitResidueFrobenius v m).toCommRingCatIso.op
  let e : Over.mk (((c).comp φ).hom) ≅ Over.mk ((c).hom) :=
    Over.isoMk i (by change φ ≫ 𝟙 S = 𝟙 S ≫ φ; simp)
  let γ : fiberFunctor (c).hom (c).finiteFibers ≅
      fiberFunctor ((c).comp φ).hom ((c).comp φ).finiteFibers :=
    fiberFunctorPointIso e.symm
  change _ = TameOrbit.postcomp ((X).awayTateComparison φ hσ c).symm (η.orbit ((c).comp φ))
  rw [← η.transport γ, TameOrbit.postcomp_comp]
  congr 1
  funext x
  apply ((X).awayTateComparison φ hσ c).injective
  change Tate.rationalBaseChange φ (X).abelian (Over.mk (c).hom) O (f x) =
    ((X).awayTateComparison φ hσ c) (((X).awayTateComparison φ hσ c).symm
      ((X).awayPath γ x))
  rw [LinearEquiv.apply_symm_apply, Tate.rationalBaseChange_relativeFrobenius]
  unfold awayPath
  dsimp only [γ]
  rw [Tate.rationalTransport_pointIso]
  congr 1
  apply congrArg (Tate.rationalTestRestrict (X).abelian O)
  apply Over.OverMorphism.ext
  have hw (k : Over.mk (((c).comp φ).hom) ⟶ Over.mk ((c).hom)) : k.left = φ := by
    have hk := Over.w k
    let k' : S ⟶ S := k.left
    change k' ≫ 𝟙 S = 𝟙 S ≫ φ at hk
    exact (Category.comp_id k').symm.trans (hk.trans (Category.id_comp φ))
  exact (hw _).trans (hw _).symm

/-- The twist identifies the pulled-back and target levels when the marked
rational Frobenius carries the source orbit to the target orbit. -/
def levelIso (η ξ : (X).AwayLevel hAway compatibility V)
    (hηξ : TameOrbit.postcomp (act (π).asHom) (η.orbit c) = ξ.orbit c) :
    WithAwayLevel.Iso
      (WithAwayLevel.mk ((X).pullbackOver φ hσ) (η.pullbackOver φ hσ))
      (WithAwayLevel.mk (X) ξ) := by
  apply FixedTuple.levelIsoOfOrbitAt (η := η.pullbackOver φ hσ) (ξ := ξ) x.twistIso
  rw [← x.traitRelativeFrobenius_orbit_pullback η, TameOrbit.postcomp_comp, ← hηξ]
  congr 1
  funext u
  rw [← x.frobenius_eq]
  change _ = (act (Rationalization.comp _ _ _ (homToHom0 (F))
    (homPToHom0 p _ _ x.twist.twist.hom))) u
  rw [Tate.rationalHomMap_comp]
  change _ = (act (homPToHom0 p _ _ x.twist.twist.hom))
    (act (Rationalization.ofHom (F)) u)
  rw [Tate.rationalHomMap_ofHom]
  rfl

theorem levelIso_tupleIso (η ξ : (X).AwayLevel hAway compatibility V)
    (hηξ : TameOrbit.postcomp (act (π).asHom) (η.orbit c) = ξ.orbit c) :
    (x.levelIso η ξ hηξ).tupleIso = x.twistIso := rfl

variable [Module.Finite ℚ A] {γ : D.rationalInvolution.PrimeToPoints p}
    (away : Z₀.AwayComparison hAway compatibility γ) (U : TameLevel D p)
    (g y : D.rationalInvolution.PrimeToPoints p)
local notation "g₀" => MulOpposite.op g⁻¹
local notation "W" => CompactOpenLevel.heckeLevel U U g₀
local notation "a₀" => CompactOpenLevel.heckeLeft U U g₀
local notation "b₀" => CompactOpenLevel.heckeRight U U g₀

/-- Recover the source orbit and a level isomorphism with prescribed underlying twist. -/
theorem exists_levelIso (hy : HeckeFixedAt U.inverseOpposite (g₀).unop⁻¹ γ y) :
    ∃ (η : (X).AwayLevel hAway compatibility W)
      (e : WithAwayLevel.Iso (((WithAwayLevel.mk (X) η).translate b₀).pullbackOver φ hσ)
        ((WithAwayLevel.mk (X) η).translate a₀)),
      e.tupleIso = x.twistIso ∧
      TameOrbit.postcomp (act x.iso.hom) (η.orbit c) =
        TameOrbit.mk W (fun u => away.η (u * ((y⁻¹).val.1 : PrimeToFiniteAdeles p ⊗[ℚ] A))) := by
  obtain ⟨η, hη, ht⟩ := markedAwayLevel away (X) x.iso x.q (π) U g y
    (rationalEndConj_intertwine x.iso Z₀.frobenius)
    (fun a => by rw [x.action]; exact rationalEndConj_intertwine x.iso (Z₀.action a))
    x.polarization hy
  exact ⟨η, x.levelIso (η.translate b₀) (η.translate a₀) ht, rfl, hη⟩

end MarkedTuple
end Langlands.Shimura.PEL.KottwitzPointCount
