import Langlands.Shimura.PEL.HarrisKottwitzIntegralFrameRealization
import Langlands.Shimura.PEL.HarrisKottwitzRegularAdelicLift

/-! # Markings before restricting to the regular fibre -/
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Coefficients.AdicSystem
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 4500000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CrystalPeriod KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open LevelHecke
private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀)}
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove K (rationalPrimePlace p))
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  {P : Prerequisites.{0}} {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
  {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {U : TameLevel D p} (RU : IntegralRepresentation Dat P hAway compatibility U)
  (g : D.rationalInvolution.PrimeToPoints p)
local notation "g₀" => MulOpposite.op g⁻¹
variable (RW : IntegralRepresentation Dat P hAway compatibility (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹)))
local notation "a₀" => CompactOpenLevel.heckeLeft U U g₀
local notation "b₀" => CompactOpenLevel.heckeRight U U g₀
local notation "a" => traitLevelMap v (RW.levelMap (a₀) RU)
local notation "b" => traitLevelMap v (RW.levelMap (b₀) RU)
local notation "κ" => LocalResidueClosure v.1
local notation "Z" => Spec (.of κ)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace Z)
variable {D v RU g RW}
variable {m : ℕ}
local notation "σ" => D.rationalInvolution
local notation "J₀" => (CompactOpenLevel.inverseOpposite U).subgroup
variable (hU : TameLevelSufficientlySmall D p U)
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
variable (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f) (hf : ∀ x ∈ DoubleCoset.doubleCoset g J₀ J₀, f x ≠ 0)
variable {θ : ℂ →+* PadicAlgCl p}
variable (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)
open MeasureTheory Langlands.GroupScheme
local notation "J" => frobeniusRegularEllipticClasses T
local notation "r" => fun i : J => tripleRepresentative D C T i.val
open IsLocalRing
local notation "e₀" => FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1))
local notation "V₀" => VirtualDatum C P v (e₀ * m)

set_option synthInstance.maxHeartbeats 300000

open VirtualDatum HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
local notation "Fp" => T.extension.field.Carrier
local notation "W" => WittVector p κ
local notation "QW" => FractionRing W

variable (i : J)
local notation "V" => fixedPointVirtualDatum (RU := RU) (RW := RW) hU hm
local notation "pts" => traitCorrespondenceFixedPoints v a b m
local notation "fr" => TripleConjugators U (g₀).unop⁻¹ T ((r) i)
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "Af" => PrimeToFiniteAdeles p
local notation "tup" z:max => IntegralRepresentation.traitVirtualTuple v RW RU a₀ b₀ m hU z

/-- Both marking equations on a fixed point, without requiring prior knowledge
of its assigned regular index. -/
structure MarkedFixedPoint (Z₀ : V₀) (Δ : VirtualDieudonne p κ)
    (away : AwayComparison hAway compatibility Z₀ ((r) i).away)
    (crystal : CrystalComparison T.extension Z₀ Δ ((r) i).delta)
    (x : fr) (z : pts) where
  iso : Rationalization.of (V z).abelian ≅ Rationalization.of Z₀.abelian
  q : ℚˣ
  intertwines : (V z).Intertwines Z₀ iso.hom
  polarization : (V z).dualWitness.rationalPullback P Z₀.dualWitness iso.hom
    Z₀.polarization = (q : ℚ) • (V z).polarization
  level :
    let := T.extension.localData.topology
    let := T.extension.localData.valuativeRel
    let := T.extension.localData.localField
    TameOrbit.postcomp
      (Langlands.AbelianScheme.Tate.rationalHomMap pt (fun m => m.Coprime p) iso.hom)
      ((tup z).representative.level.orbit (traitAwayPoint v)) =
    TameOrbit.mk _ (fun u => away.η (u * ((x.pair.1⁻¹).val.1 : Af ⊗[ℚ] A)))
  lattice : letI := T.extension.localData.topology
            let := T.extension.localData.valuativeRel
            let := T.extension.localData.localField
            letI := Δ.charP
            letI := Δ.perfect
            let s := markingShift c T hv Z₀ Δ crystal
            let y := (markingBack c T ((r) i).delta)^[s] x.pair.2
            ∀ u : Fp ⊗[ℚ] A,
              (∀ w : (Δ.realization.obj ((V z).abelian.pDivisibleGroup p)).X,
                crystal.η u (Δ.pull p κ Z₀.abelian (V z).abelian iso.inv (1 ⊗ₜ[W] w)) ∈
                  (algebraMap W QW).range) ↔
              u * (y.val.1 : Fp ⊗[ℚ] A) ∈ periodReference T.extension Dat

namespace MarkedFixedPoint

omit [IsCMField K] [Module.Finite ℚ A] [IsScalarTower E K A] [IsScalarTower ℚ K A] in
theorem point_ext {R : Type} [CommRing R] [Algebra ℚ R]
    {x y : D.rationalInvolution.Points R}
    (hxy : (x.val.1 : R ⊗[ℚ] A) = (y.val.1 : R ⊗[ℚ] A)) : x = y := by
  let : IsSimpleRing A := D.simple
  let : Module.Free ℚ R := Module.Free.of_divisionRing ℚ R
  let : Module.Flat ℚ R := Module.Flat.of_free
  have hinj : Function.Injective (algebraMap R (R ⊗[ℚ] A)) :=
    Algebra.TensorProduct.includeLeft_injective (S := R) (algebraMap ℚ A).injective
  apply Subtype.ext
  refine Prod.ext (Units.ext hxy) (Units.ext (hinj ?_))
  have hx := (((σ).baseChange R).mem_similitudes_iff x.val).mp x.property
  have hy := (((σ).baseChange R).mem_similitudes_iff y.val).mp y.property
  rw [← hx, ← hy, hxy]

local notation "c₁" => traitAwayPoint v
local notation "act" => Tate.rationalHomMap pt (fun l : ℕ => l.Coprime p)
omit [IsCMField K] [Module.Finite ℚ A] [IsScalarTower ℚ K A] in
private theorem tate_intertwines {l : ℕ} {X Y : VirtualDatum C P v l}
    (d : Hom0 X.abelian Y.abelian) (hd : X.Intertwines Y d)
    (w : Tate.RationalAway X.abelian pt p) :
    act d (act X.frobenius.asHom w) = act Y.frobenius.asHom (act d w) := by
  have hcomm : (act d).comp (act X.frobenius.asHom) =
      (act Y.frobenius.asHom).comp (act d) := by
    rw [← Tate.rationalHomMap_comp, ← Tate.rationalHomMap_comp]
    exact congrArg (fun m₀ : Hom0 X.abelian Y.abelian => act m₀) hd.1
  exact DFunLike.congr_fun hcomm w

omit [IsCMField K] in
private theorem tate_frobenius {y : traitGeometricBase v ⟶ RW.scheme}
    (t₀ : IntegralRepresentation.FixedTuple RW a₀ b₀ (traitGeometricFrobenius v m) y)
    (η : t₀.representative.tuple.AwayFrame hAway compatibility (c₁))
    (hη : t₀.representative.level.orbit (c₁) = TameOrbit.mk _ (fun u => η.1 u)) :
    act (virtualDatumOfFixedTuple t₀ hm).frobenius.asHom (η.1 1) =
      η.1 (1 * ((t₀.traitFramedFrobenius η hη).val.1 : Af ⊗[ℚ] A)) := by
  change act (traitVirtualTwist t₀ hm).frobenius.asHom (η.1 1) = _
  rw [traitVirtualTwist_frobenius]
  exact t₀.traitFramedFrobenius_apply η hη 1

local notation "ref" => tripleRepresentative D C T i.val
local notation "W₀" => CompactOpenLevel.heckeLevel U U g₀
local notation "VA" => Af ⊗[ℚ] A
omit [IsCMField K] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem away_conj_of_transition {l : ℕ} {X Y : VirtualDatum C P v l}
    (d : Hom0 X.abelian Y.abelian) (hd : X.Intertwines Y d)
    {γ₀ γ : (σ).PrimeToPoints p} (away : AwayComparison hAway compatibility Y γ₀)
    (η : VA → Tate.RationalAway X.abelian pt p)
    (hF : act X.frobenius.asHom (η 1) = η (1 * (γ.val.1 : VA)))
    (u : (σ).PrimeToPoints p)
    (hframe : ∀ x, act d (η x) = away.η (x * (u.val.1 : VA))) :
    IsConj γ₀ γ := by
  have h₀ := tate_intertwines (X := X) (Y := Y) d hd (η 1)
  have h₁ := congrArg (act d) hF
  have h₂ := congrArg (act Y.frobenius.asHom) (hframe 1)
  have h₃ := (hframe (1 * (γ.val.1 : VA))).symm.trans (h₁.symm.trans
    (h₀.trans (h₂.trans (away.frobenius (1 * (u.val.1 : VA))))))
  have h₄ := away.η.injective h₃
  rw [one_mul, one_mul] at h₄
  refine isConj_iff.mpr ⟨u, (mul_inv_eq_iff_eq_mul).mpr ?_⟩
  exact point_ext (D := D) (x := u * γ₀) (y := γ * u) h₄.symm

omit [IsCMField K] in
private theorem away_conj_of_level {y : traitGeometricBase v ⟶ RW.scheme}
    (t₀ : IntegralRepresentation.FixedTuple RW a₀ b₀ (traitGeometricFrobenius v m) y)
    (η : t₀.representative.tuple.AwayFrame hAway compatibility (c₁))
    (hη : t₀.representative.level.orbit (c₁) = TameOrbit.mk _ (fun u => η.1 u))
    {Y : V₀} {γ₀ : (σ).PrimeToPoints p} (away : AwayComparison hAway compatibility Y γ₀)
    (d : Hom0 (virtualDatumOfFixedTuple t₀ hm).abelian Y.abelian)
    (hd : (virtualDatumOfFixedTuple t₀ hm).Intertwines Y d) (u₀ : (σ).PrimeToPoints p)
    (hlev : TameOrbit.postcomp (act d) (t₀.representative.level.orbit (c₁)) =
      TameOrbit.mk _ (fun x => away.η (x * (u₀.val.1 : VA)))) :
    IsConj γ₀ (t₀.traitFramedFrobenius η hη) := by
  rw [hη, TameOrbit.postcomp_mk] at hlev
  let := precomposition (D := D) (p := p) (Tate.RationalAway Y.abelian pt p)
  obtain ⟨k, _, hk⟩ := (RightOrbit.mk_eq_mk (W₀).subgroup _ _).mp hlev.symm
  refine away_conj_of_transition (X := virtualDatumOfFixedTuple t₀ hm) (Y := Y)
    (γ := t₀.traitFramedFrobenius η hη) d hd away (fun x => η.1 x)
    (tate_frobenius hm t₀ η hη) (k.unop * u₀) ?_
  intro x₀
  change act d (η.1 x₀) = away.η (x₀ * ((k.unop.val.1 : VA) * (u₀.val.1 : VA)))
  rw [← mul_assoc]
  exact congrFun hk x₀

variable {hU c T hm hv i}
variable {Z₀ : VirtualDatum C P v (FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * m)}
    {Δ : VirtualDieudonne p (LocalResidueClosure v.1)}
    {away : AwayComparison hAway compatibility Z₀ (tripleRepresentative D C T i.val).away}
    {crystal : CrystalComparison T.extension Z₀ Δ (tripleRepresentative D C T i.val).delta}
    {x : TripleConjugators U (MulOpposite.op g⁻¹).unop⁻¹ T (tripleRepresentative D C T i.val)}
    {z : traitCorrespondenceFixedPoints v (traitLevelMap v (RW.levelMap (CompactOpenLevel.heckeLeft U U (MulOpposite.op g⁻¹)) RU))
      (traitLevelMap v (RW.levelMap (CompactOpenLevel.heckeRight U U (MulOpposite.op g⁻¹)) RU)) m}
    (M : MarkedFixedPoint (RU := RU) (RW := RW) hU c T hm hv i Z₀ Δ away crystal x z)
local notation "t" => tup z
local notation "cm" => fixedPointCMData hU z c hdiv q₀ hq cq wq f hs hf T hm hv Kp he

include M in
theorem away_conj : IsConj (ref).away (cm).val.away := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  rw [(cm).property.2]
  exact away_conj_of_level hm (t) _ _ away M.iso.hom M.intertwines x.pair.1⁻¹ M.level

include M in
theorem rational_conj :
    IsConj ((σ).diagonalPoints (AlgebraicClosure ℚ) (ref).rational)
      ((σ).diagonalPoints (AlgebraicClosure ℚ) (cm).val.rational) := by
  let w := hU.choose
  let : Algebra ℚ (FiniteCompletion ℚ w.1) :=
    IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ w.1
  let : Algebra ℚ (AlgebraicClosure (FiniteCompletion ℚ w.1)) :=
    AlgebraicClosure.instAlgebra (FiniteCompletion ℚ w.1)
  let localMap := DefiniteForms.primeToLocalMap σ p w
  let geom := (σ).pointsMap (IsScalarTower.toAlgHom ℚ (FiniteCompletion ℚ w.1) (AlgebraicClosure (FiniteCompletion ℚ w.1)))
  have hi : (ref).HasMatchingAwayComponents := i.val.out.property.2.1
  have hx := M.away_conj hdiv q₀ hq cq wq f hs hf Kp he
  exact D.isGeometricallyConjugate_of_isConj_diagonalPoints (AlgebraicClosure (FiniteCompletion ℚ w.1))
    (((hi w).trans (geom.map_isConj (localMap.map_isConj hx))).trans
      ((cm).property.1.matching.2.1 w).symm)

end MarkedFixedPoint
end Langlands.Shimura.PEL.KottwitzPointCount
