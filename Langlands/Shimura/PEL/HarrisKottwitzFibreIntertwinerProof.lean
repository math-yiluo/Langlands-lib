import Langlands.Shimura.PEL.HarrisKottwitzFibreIntertwiner
import Langlands.Shimura.PEL.HarrisKottwitzVirtualIntertwinerProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayHodge
import Langlands.Shimura.PEL.HarrisAwayFrameIntegralOrbit
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalFrameLattice

/-! # Away matching and rational comparison on a regular fibre -/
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
set_option maxHeartbeats 1600000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CrystalPeriod KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open LevelHecke
open scoped KottwitzLocal
private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier
open IsLocalRing

open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open AlgebraInvolution PrimeToFiniteAdeleCoordinates

variable
    {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
    [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
    [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap F₀ K) τ₀)}
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)}
    {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {U : TameLevel D p} {RU : IntegralRepresentation Dat P hAway compatibility U}
    {g : D.rationalInvolution.PrimeToPoints p}
    {RW : IntegralRepresentation Dat P hAway compatibility (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹))}
    {m : ℕ}

local notation "Af" => PrimeToFiniteAdeles p
local notation "V" => Af ⊗[ℚ] A
local notation "a₀" => CompactOpenLevel.heckeLeft U U (MulOpposite.op g⁻¹)
local notation "b₀" => CompactOpenLevel.heckeRight U U (MulOpposite.op g⁻¹)
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "κ" => LocalResidueClosure v.1

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (.of κ)))

section Tuple

variable {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a₀ b₀ (traitGeometricFrobenius v m) y)

local notation "X₀" => t.representative.tuple

omit [IsCMField K] in
private theorem frame_left (η : (X₀).AwayFrame hAway compatibility (traitAwayPoint v))
    (a : A) (x : V) :
    Tate.rationalHomMap pt (fun k => k.Coprime p) ((X₀).rationalAction a).asHom (η.1 x) =
      η.1 ((1 ⊗ₜ[ℚ] a) * x) := by
  let := scalarExtensionAlgebraModule A A Af
  let := Tate.primeToFiniteAdeleAlgebraModule (X₀).abelian pt hAway (X₀).rationalAction
  have hmul : (a ⊗ₜ[ℚ] (1 : Af)) • x = ((1 : Af) ⊗ₜ[ℚ] a) * x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add, mul_add, hx, hy]
    | tmul l b => rw [scalarExtensionAlgebraModule_tmul_smul, Algebra.TensorProduct.tmul_mul_tmul]; rfl
  rw [← hmul, η.1.map_smul]
  change _ = Tate.primeToFiniteAdeleAlgebraAction (X₀).abelian pt hAway (X₀).rationalAction
    (a ⊗ₜ[ℚ] (1 : Af)) (η.1 x)
  rw [Tate.primeToFiniteAdeleAlgebraAction_tmul, _root_.map_one]
  rfl

omit [IsCMField K] in
private theorem tuple_matchesAway (hm : 0 < m)
    (η : (X₀).AwayFrame hAway compatibility (traitAwayPoint v))
    (hη : t.representative.level.orbit (traitAwayPoint v) = TameOrbit.mk _ (fun x => η.1 x))
    (γ : D.rationalInvolution.PrimeToPoints p)
    (hc : IsConj γ (t.traitFramedFrobenius η hη)) :
    (virtualDatumOfFixedTuple t hm).MatchesAway hAway compatibility γ (fun _ => 1) := by
  obtain ⟨u, hu⟩ := right_conjugator hc
  let ξ := AwayFrame.precomp η (MulOpposite.op u)
  let := GroupScheme.Tate.primeToFiniteAdeleModule (X₀).abelian.toGrp pt hAway
  let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((pt).left, ⊤) hAway
  obtain ⟨s, hs⟩ := ξ.2
  refine ⟨ξ.toAwayLinearEquiv, s.symm, frame_left t ξ, ?_, ?_⟩
  · intro x
    have he := congrArg (fun f : End0 (X₀).abelian => f.asHom) (traitVirtualTwist_frobenius t hm)
    change Tate.rationalHomMap pt (fun k => k.Coprime p) (traitVirtualTwist t hm).frobenius.asHom
      (ξ.1 x) = ξ.1 (x * (γ.val.1 : V))
    rw [he]
    change t.traitFrobeniusAwayMap (η.1 (x * (u.val.1 : V))) = η.1 (x * (γ.val.1 : V) * (u.val.1 : V))
    rw [t.traitFramedFrobenius_apply η hη, mul_assoc, mul_assoc, hu]
  · intro w x y
    have hp : (virtualDatumOfFixedTuple t hm).changeForm 1 = (virtualDatumOfFixedTuple t hm).polarization :=
      id0_comp0 _
    dsimp only
    rw [hp]
    change eval p w (s.symm ((X₀).awayWeil hAway compatibility (traitAwayPoint v) (ξ.1 x) (ξ.1 y))) = _
    rw [hs, LinearEquiv.symm_apply_apply]

omit [IsCMField K] in
private theorem tuple_multiplier (hm : 0 < m)
    (η : (X₀).AwayFrame hAway compatibility (traitAwayPoint v))
    (hη : t.representative.level.orbit (traitAwayPoint v) = TameOrbit.mk _ (fun x => η.1 x)) :
    Points.multiplier D.rationalInvolution Af (t.traitFramedFrobenius η hη) =
      Units.map (algebraMap ℚ Af).toMonoidHom (virtualDatumOfFixedTuple t hm).multiplier := by
  exact (t.traitFramedFrobenius_multiplier η hη).trans
    (congrArg (Units.map (algebraMap ℚ Af).toMonoidHom) (virtualMultiplier_trait t).symm)

end Tuple

variable
    (hU : TameLevelSufficientlySmall D p U)
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f) (hf : ∀ x ∈ DoubleCoset.doubleCoset g (CompactOpenLevel.inverseOpposite U).subgroup
      (CompactOpenLevel.inverseOpposite U).subgroup, f x ≠ 0)
    {θ : ℂ →+* PadicAlgCl p}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)
    (i : frobeniusRegularEllipticClasses T)

local notation "Y₀" => fixedPointRegularFibre (RU := RU) (RW := RW)
    hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i
local notation "τ" => tripleRepresentative D C T i.val
local notation "Y" z:arg => fixedPointVirtualDatum (RU := RU) (RW := RW) hU hm (z : Y₀).val
local notation "t" z:arg => traitVirtualTuple v RW RU a₀ b₀ m hU (z : Y₀).val
local notation "rep" z:arg => (t z).representative.level.represented (traitAwayPoint v)

private theorem fibre_conjugate (z : Y₀) :
    IsConj (τ).away ((t z).traitFramedFrobenius (rep z).choose (rep z).choose_spec) := by
  have heq := (fixedPointRegularIndex_eq_iff hU z.val c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i).mp
    z.property.symm
  have ha := heq.2.1
  rw [(fixedPointCMData hU z.val c hdiv q₀ hq cq wq f hs hf T hm hv Kp he).property.2] at ha
  exact ha

/-- The original polarization matches the chosen representative away from `p`,
with no change at any of the retained places. -/
theorem fixedPoint_matchesAway (z : Y₀) :
    (Y z).MatchesAway hAway compatibility (τ).away (fun _ => 1) :=
  tuple_matchesAway (t z) hm (rep z).choose (rep z).choose_spec (τ).away
    (fibre_conjugate (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i z)

omit [IsCMField K] [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem rational_multiplier {M : Type} [Field M] [Algebra ℚ M] (r : KottwitzTriple D p M)
    (hr : r.HasMatchingAwayComponents) (δ : D.rationalInvolution.PrimeToPoints p)
    (hc : IsConj r.away δ) (q : ℚˣ)
    (hδ : Points.multiplier D.rationalInvolution Af δ = Units.map (algebraMap ℚ Af).toMonoidHom q) :
    D.rationalInvolution.multiplier r.rational = q := by
  have hmu := (Points.multiplier D.rationalInvolution Af).map_isConj hc
  have ha := (r.matching_multiplier hr).trans ((isConj_iff_eq.mp hmu).trans hδ)
  rw [diagonalPoints_multiplier] at ha
  have : Nontrivial Af := by
    obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (p + 1)
    let w := (placeAwayPrimeEquiv p).symm ⟨⟨q, hp⟩, (Nat.coprime_primes hp Fact.out).mpr (by omega)⟩
    exact (padicEval p w).toRingHom.domain_nontrivial
  exact Units.map_injective (algebraMap ℚ Af).injective ha

omit [IsCMField K] in
private theorem of_matches {M : Type} [Field M] [Algebra ℚ M] (r : KottwitzTriple D p M)
    {k : ℕ} (Z : VirtualReference C P v k hAway r.rational) (X : VirtualDatum C P v k)
    (hr : IsRegularRational D r.rational) (hmatch : r.HasMatchingAwayComponents)
    (hμ : D.rationalInvolution.multiplier r.rational = X.multiplier)
    (hx : X.MatchesAway hAway compatibility r.away (fun _ => 1)) :
    Z.X.multiplier = X.multiplier ∧
    ∃ e : Rationalization.of Z.X.abelian ≅ Rationalization.of X.abelian, Z.X.Intertwines X e.hom := by
  obtain ⟨η, _, ha, hπ, _⟩ := hx
  exact ⟨Z.multiplier.trans hμ,
    Z.exists_intertwiner r X hr hmatch r.away (IsConj.refl _) ⟨η, ha, hπ⟩⟩

private theorem fibre_multiplier (z : Y₀) : D.rationalInvolution.multiplier (τ).rational = (Y z).multiplier :=
  rational_multiplier τ i.val.out.property.2.1 _
    (fibre_conjugate (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i z)
    (Y z).multiplier (tuple_multiplier (t z) hm (rep z).choose (rep z).choose_spec)

/-- The unpolarized rational isomorphism from the reference to the geometric
fixed point preserves the full virtual multiplier. -/
theorem fixedPoint_intertwiner
    (Z₀ : VirtualReference C P v (FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * m)
      hAway (tripleRepresentative D C T i.val).rational)
    (z : Y₀) :
    HarrisKottwitzFibreIntertwinerStatement (RU := RU) (RW := RW)
      hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i Z₀ z :=
  of_matches (compatibility := compatibility) τ Z₀ (Y z) i.property i.val.out.property.2.1
    (fibre_multiplier (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i z)
    (fixedPoint_matchesAway (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i z)

end Langlands.Shimura.PEL.KottwitzPointCount
