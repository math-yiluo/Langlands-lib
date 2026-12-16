import Langlands.Shimura.PEL.HarrisKottwitzMarkedTwistLevel
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIsoFrames
import Langlands.Shimura.PEL.HarrisKottwitzCrystalIntegralDual

/-! # Transport of a marking to a fixed tuple -/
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

open private PrimeToPIso.rationalIntertwines from Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIsoFrames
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
    {U W : TameLevel D p} {RW : IntegralRepresentation Dat P hAway compatibility W}
    {a b : W ⟶ U} {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a b (traitGeometricFrobenius v m) y)
    {η : x.tuple.AwayLevel hAway compatibility W}
    (i : WithAwayLevel.Iso t.representative (WithAwayLevel.mk x.tuple η))
local notation "c" => traitAwayPoint v
local notation "act" => Tate.rationalHomMap (Over.mk (c).hom) (fun l : ℕ => l.Coprime p)
local notation "Y" => t.representative.tuple
local notation "B₀" => t.representative.tuple.abelian
local notation "j" => i.tupleIso.iso
local notation "j₀" => homPToHom0 p (B₀) (B) (j).hom
local notation "τ" => t.virtualIso.tupleIso.iso
local notation "π" => rationalEndConj x.iso Z₀.frobenius

/-- The marking precomposed with a prime-to-p change of representative. -/
def recoveredIso : Rationalization.of (B₀) ≅ Rationalization.of Z₀.abelian :=
  ((primeToPRationalization p Sκ).mapIso (j)).trans x.iso

local notation "e" => x.recoveredIso t i

variable (hm : 0 < m)
local notation "Z" => virtualDatumOfFixedTuple t hm

private theorem twist_square {S : Scheme} (σ : S ⟶ S) (hs : (p : Γ(S, ⊤)) = 0)
    (n : ℕ) (hσ' : σ = S.iterateFrobenius Fact.out hs n)
    {A₁ A₂ A₃ : AbelianScheme S}
    (u : (CoefficientExtension.of ((baseChange σ).obj A₁) : PrimeToPCategory p S) ≅
      CoefficientExtension.of A₁)
    (w : (CoefficientExtension.of ((baseChange σ).obj A₂) : PrimeToPCategory p S) ≅
      CoefficientExtension.of A₂)
    (a : HomP p A₁ A₂) (d : Hom0 A₂ A₃) (π₁ : End0 A₂) (π₂ : End0 A₃)
    (ht : compP p ((baseChange σ).obj A₁) A₁ A₂ u.hom a =
      compP p ((baseChange σ).obj A₁) ((baseChange σ).obj A₂) A₂ (baseChangeHomP p σ a) w.hom)
    (h₁ : endPToEnd0 p A₂ (virtualFrobeniusP σ hs n hσ' w) = π₁)
    (h₂ : comp0 _ _ _ π₁.asHom d = comp0 _ _ _ d π₂.asHom) :
    comp0 _ _ _ (endPToEnd0 p A₁ (virtualFrobeniusP σ hs n hσ' u)).asHom
      (comp0 _ _ _ (homPToHom0 p A₁ A₂ a) d) =
    comp0 _ _ _ (comp0 _ _ _ (homPToHom0 p A₁ A₂ a) d) π₂.asHom := by
  have hn := relativeFrobenius_naturalityP Fact.out hs n hσ' p a
  have hi : compP p A₁ A₁ A₂ (virtualFrobeniusP σ hs n hσ' u).asHom a =
      compP p A₁ A₂ A₂ a (virtualFrobeniusP σ hs n hσ' w).asHom := by
    change compP p A₁ A₁ A₂ (compP p A₁ ((baseChange σ).obj A₁) A₁
      (homToHomP p (relativeFrobenius Fact.out hs n hσ' A₁)) u.hom) a =
      compP p A₁ A₂ A₂ a (compP p A₂ ((baseChange σ).obj A₂) A₂
        (homToHomP p (relativeFrobenius Fact.out hs n hσ' A₂)) w.hom)
    rw [compP_assoc, ht, ← compP_assoc, ← hn, compP_assoc]
  have h := congrArg (homPToHom0 p A₁ A₂) hi
  rw [homPToHom0_compP, homPToHom0_compP] at h
  have ha : comp0 A₁ A₁ A₂ (endPToEnd0 p A₁ (virtualFrobeniusP σ hs n hσ' u)).asHom
        (homPToHom0 p A₁ A₂ a) = comp0 A₁ A₂ A₂ (homPToHom0 p A₁ A₂ a) π₁.asHom := by
    rw [← h₁]
    exact h
  rw [← comp0_assoc, ha, comp0_assoc, h₂, comp0_assoc]

theorem recoveredIso_intertwines
    (ht : t.virtualIso.tupleIso.trans i.tupleIso =
      (i.tupleIso.pullbackOver φ hσ).trans x.twistIso) :
    (Z).Intertwines Z₀ (e).hom := by
  constructor
  · have hu := (traitVirtualTwist t hm).rational_frobeniusP
    change comp0 _ _ _ (traitVirtualTwist t hm).frobenius.asHom (e).hom = _
    rw [← hu]
    refine twist_square (S := Sκ) φ hc (r) hφ (A₁ := B₀) (A₂ := B) (A₃ := Z₀.abelian)
      (τ) x.twist.twist (j).hom x.iso.hom (π) Z₀.frobenius ?_ x.twist.rational
      (rationalEndConj_intertwine x.iso Z₀.frobenius)
    exact congrArg (fun k => k.iso.hom) ht
  · intro d
    change comp0 (B₀) (B₀) _ ((Y).rationalAction d).asHom (comp0 (B₀) (B) _ (j₀) x.iso.hom) =
      comp0 (B₀) _ _ (comp0 (B₀) (B) _ (j₀) x.iso.hom) (Z₀.action d).asHom
    have ha : comp0 (B₀) (B₀) (B) ((Y).rationalAction d).asHom (j₀) =
        comp0 (B₀) (B) (B) (j₀) ((X).rationalAction d).asHom :=
      PrimeToPIso.rationalIntertwines i.tupleIso d
    rw [← comp0_assoc, ha, comp0_assoc, comp0_assoc, x.action]
    exact congrArg (comp0 _ _ _ (j₀)) (rationalEndConj_intertwine x.iso (Z₀.action d))

theorem recoveredIso_polarization :
    (Z).dualWitness.rationalPullback P Z₀.dualWitness (e).hom Z₀.polarization =
      ((x.q * Units.map (toRat p).toMonoidHom i.tupleIso.scalar : ℚˣ) : ℚ) • (Z).polarization := by
  have h := congrArg (homPToHom0 p (B₀) ((Y).dualWitness.dual P)) i.tupleIso.polarization_eq
  rw [DualWitness.homPToHom0_pullbackP, homPToHom0_smul] at h
  have h' : (Y).dualWitness.rationalPullback P (X).dualWitness (j₀) (homPToHom0 p _ _ (X).polarization) =
      toRat p i.tupleIso.scalar • homPToHom0 p _ _ (Y).polarization := h
  change (Y).dualWitness.rationalPullback P Z₀.dualWitness (comp0 (B₀) (B) _ (j₀) x.iso.hom)
    Z₀.polarization = _
  rw [DualWitness.rationalPullback_comp P _ (X).dualWitness, x.polarization,
    DualWitness.rationalPullback_smul, h', smul_smul]
  rfl

theorem recoveredIso_orbit :
    TameOrbit.postcomp (act (e).hom) (t.representative.level.orbit c) =
      TameOrbit.postcomp (act x.iso.hom) (η.orbit c) := by
  have hi : TameOrbit.postcomp (act (j₀)) (t.representative.level.orbit c) = η.orbit c :=
    i.orbit_eq c
  rw [← hi, TameOrbit.postcomp_comp]
  congr 1
  funext u
  change (act (Rationalization.comp _ _ _ (j₀) x.iso.hom)) u = _
  rw [Tate.rationalHomMap_comp]
  rfl

variable (Δ : VirtualDieudonne p (LocalResidueClosure v.1))
local notation "R" => WittVector p κ
local notation "Q" => FractionRing (R)

theorem recoveredIso_lattice :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ l : (Δ.realization.obj (Z₀.abelian.pDivisibleGroup p)).RationalSpace → Q,
    (∀ w : (Δ.realization.obj ((B₀).pDivisibleGroup p)).X,
      l (Δ.pull p κ _ _ (e).inv (1 ⊗ₜ[R] w)) ∈ (algebraMap R Q).range) ↔
    (∀ w : (Δ.realization.obj ((B).pDivisibleGroup p)).X,
      l (Δ.pull p κ _ _ x.iso.inv (1 ⊗ₜ[R] w)) ∈ (algebraMap R Q).range) := by
  let := Δ.charP
  let := Δ.perfect
  intro l
  have hi : IsPrimeToPQuasiIsogeny p (j).inv := (j).isIso_inv
  let u := Δ.integralEquiv (j).inv hi
  have he : (e).inv = comp0 Z₀.abelian (B) (B₀) x.iso.inv (homPToHom0 p _ _ (j).inv) := rfl
  rw [he, Δ.pull_comp, Δ.pull_homP]
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
  constructor
  · intro h w
    obtain ⟨v, rfl⟩ := u.surjective w
    exact h v
  · exact fun h w => h (u w)

end MarkedTuple
end Langlands.Shimura.PEL.KottwitzPointCount
