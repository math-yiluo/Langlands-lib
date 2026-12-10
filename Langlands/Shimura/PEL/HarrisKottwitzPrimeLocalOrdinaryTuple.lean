import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationEqualDegreeRay
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationIsoTransport
import Langlands.AbelianScheme.PrimeToPIsogenyConstantDegree
import Langlands.AbelianScheme.Tate.PrimeToPIntegralLatticeReflection
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalActionLocus
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalBaseChange

/-! # Harris tuples from ordinary polarized moduli -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    {P : Prerequisites.{0}} {S : Scheme.{0}} [IsLocallyNoetherian S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))} {d m : ℕ}

local notation "g" => (Module.finrank ℚ E * n ^ 2)

/-- Localize an ordinary datum with a compatible action at the prime `p`.
Constant degree prime to `p` makes its actual polarization invertible in
the localized category, over the whole locally Noetherian base. -/
def tupleOfOrdinary (X : Datum P S g d m) (hp : d.Coprime p)
    (i : Dat.integerOrder →+* CategoryTheory.End X.abelian)
    (hi : Dat.CompatibleIntegerOrderAction s P X.dualWitness X.polarization i) :
    HarrisKottwitzPrimeLocalTuple Dat P s where
  abelian := X.abelian
  projective := X.dualWitness.isLocallyHProjective P X.polarization X.polarized
  dimension := X.dimension
  dualWitness := X.dualWitness
  polarization := homToHomP p X.polarization
  isPolarization := by
    have hp₂ := hp.pow_left 2
    refine X.dualWitness.isPrimeToPPolarization_homToHomP P p X.polarized
      ⟨X.polarized.1, fun y => X.degree y ▸ hp₂⟩ ?_
    exact (primeToPIsoOfConstantDegree X.polarized.1 X.degree hp₂).isIso_hom
  action := Dat.localizedIntegerOrderAction X.abelian i
  rosati := hi.1
  determinant := hi.2

section Pullback

variable {T : Scheme.{0}} [IsLocallyNoetherian T]
    {t : T ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    (X : Datum P S (Module.finrank ℚ E * n ^ 2) d m) (hp : d.Coprime p)
    (i : Dat.integerOrder →+* CategoryTheory.End X.abelian)
    (hi : Dat.CompatibleIntegerOrderAction s P X.dualWitness X.polarization i)
    (b : T ⟶ S) (hb : b ≫ s = t)

local notation "X₀" => tupleOfOrdinary (P := P) (s := s) (d := d) (m := m) Dat X hp i hi
local notation "Y₀" => HarrisKottwitzPrimeLocalTuple.pullbackOver (Dat := Dat) (P := P)
  (s := s) (t := t) X₀ b hb
local notation "iT" => RingHom.comp (baseChangeEnd b X.abelian) i

omit [IsLocallyNoetherian S] [IsLocallyNoetherian T] in
private theorem ordinaryPullback_polarization {B : AbelianScheme S} (W : DualWitness B)
    (W' : DualWitness ((baseChange b).obj B)) (μ : B ⟶ W.dual P) :
    W.pullbackPMap P p b W' (homToHomP p μ) = homToHomP p (W.pullbackMap P b W' μ) :=
  W.pullbackPMap_tmul P p b W' (1 : PrimeLocalIntegers p) μ

include hp hi hb in
/-- The pullback of a compatible actual action remains compatible with the
polarization and determinant condition. -/
theorem compatibleIntegerOrderAction_pullback :
    Dat.CompatibleIntegerOrderAction t P (X.pullback b).dualWitness
      (X.pullback b).polarization iT := by
  let Y : HarrisKottwitzPrimeLocalTuple Dat P t := Y₀
  have ha : Y.action = Dat.localizedIntegerOrderAction (X.pullback b).abelian iT :=
    Dat.localizedIntegerOrderAction_baseChange X.abelian b i
  have hpol : Y.polarization = homToHomP p (X.pullback b).polarization :=
    ordinaryPullback_polarization (P := P) (p := p) b X.dualWitness
      (X.dualWitness.pullback P b) X.polarization
  have hr : Y.dualWitness.RosatiCompatible P p Dat.orderInvolution
      (homToHomP p (X.pullback b).polarization)
      (Dat.localizedIntegerOrderAction (X.pullback b).abelian iT).toRingHom :=
    hpol ▸ ha ▸ Y.rosati
  have hd : Dat.DeterminantCondition t (X.pullback b).abelian
      (Dat.localizedIntegerOrderAction (X.pullback b).abelian iT) :=
    ha ▸ Y.determinant
  exact ⟨hr, hd⟩

/-- Localizing an ordinary datum at `p` commutes with its actual pullback. -/
theorem tupleOfOrdinary_pullback
    (hiT : Dat.CompatibleIntegerOrderAction t P (X.pullback b).dualWitness
      (X.pullback b).polarization iT) :
    tupleOfOrdinary (P := P) (S := T) (s := t) (d := d) (m := m)
      Dat (X.pullback b) hp iT hiT = Y₀ := by
  have hpol := (ordinaryPullback_polarization (P := P) (p := p) b X.dualWitness
    (X.dualWitness.pullback P b) X.polarization).symm
  have ha := (Dat.localizedIntegerOrderAction_baseChange X.abelian b i).symm
  unfold tupleOfOrdinary HarrisKottwitzPrimeLocalTuple.pullbackOver
  congr 1

end Pullback

variable {Dat} {X Y : Datum P S (Module.finrank ℚ E * n ^ 2) d m} {hp : d.Coprime p}
    {i : Dat.integerOrder →+* CategoryTheory.End X.abelian}
    {j' : Dat.integerOrder →+* CategoryTheory.End Y.abelian}
    {hi : Dat.CompatibleIntegerOrderAction s P X.dualWitness X.polarization i}
    {hj : Dat.CompatibleIntegerOrderAction s P Y.dualWitness Y.polarization j'}

local notation "Xₚ" =>
  tupleOfOrdinary (P := P) (s := s) (d := d) (m := m) Dat X hp i hi
local notation "Yₚ" =>
  tupleOfOrdinary (P := P) (s := s) (d := d) (m := m) Dat Y hp j' hj

/-- An actual polarized isomorphism intertwining the integer-order actions
localizes to a Harris isomorphism of scalar one. -/
def primeToPIsoOfOrdinary (f : PolarizedIso X Y)
    (hf : ∀ b : Dat.integerOrder, (i b).asHom ≫ f.abelianIso.hom =
      f.abelianIso.hom ≫ (j' b).asHom) :
    HarrisKottwitzPrimeLocalTuple.PrimeToPIso (Dat := Dat) (P := P) (s := s) Xₚ Yₚ where
  iso := (CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso f.abelianIso
  scalar := 1
  intertwines b := by
    let c := homToHomP p f.abelianIso.hom
    let iₚ := CategoryTheory.End.linearEquiv.toLinearMap.comp
      (Dat.localizedIntegerOrderAction X.abelian i).toLinearMap
    let jₚ := CategoryTheory.End.linearEquiv.toLinearMap.comp
      (Dat.localizedIntegerOrderAction Y.abelian j').toLinearMap
    let F := ((compP p X.abelian X.abelian Y.abelian).flip c).comp iₚ
    let G := ((compP p X.abelian Y.abelian Y.abelian) c).comp jₚ
    change F b = G b
    apply LinearMap.congr_fun (Dat.integerOrderLinearMap_ext fun x => ?_) b
    change compP p _ _ _ ((Dat.localizedIntegerOrderAction X.abelian i)
      (Dat.integerOrderInclusion x)).asHom c =
        compP p _ _ _ c ((Dat.localizedIntegerOrderAction Y.abelian j')
          (Dat.integerOrderInclusion x)).asHom
    simp only [localizedIntegerOrderAction_apply_inclusion, endToEndP_apply, c, compP_homToHomP]
    exact congrArg (homToHomP p) (hf x)
  polarization_eq := by
    change X.dualWitness.pullbackP P p Y.dualWitness (homToHomP p f.abelianIso.hom)
      (homToHomP p Y.polarization) = (1 : PrimeLocalIntegers p) • homToHomP p X.polarization
    rw [DualWitness.pullbackP, DualWitness.dualP_homToHomP,
      compP_homToHomP, compP_homToHomP, Category.assoc, ← f.polarization_eq, one_smul]

/-- The actual map lifting a localized equivariant isomorphism already
intertwines the integer-order actions. -/
theorem tupleOfOrdinary_intertwines
    (e : HarrisKottwitzPrimeLocalTuple.PrimeToPIso (Dat := Dat) (P := P) (s := s) Xₚ Yₚ)
    (f : X.abelian ≅ Y.abelian)
    (hf : homToHomP (A := X.abelian) (B := Y.abelian) p f.hom = e.iso.hom)
    (b : Dat.integerOrder) :
    (i b).asHom ≫ f.hom = f.hom ≫ (j' b).asHom := by
  have he := e.intertwines (Dat.integerOrderInclusion b)
  change compP p X.abelian X.abelian Y.abelian ((Dat.localizedIntegerOrderAction X.abelian i)
    (Dat.integerOrderInclusion b)).asHom e.iso.hom =
      compP p X.abelian Y.abelian Y.abelian e.iso.hom ((Dat.localizedIntegerOrderAction Y.abelian j')
        (Dat.integerOrderInclusion b)).asHom at he
  simp only [← hf, localizedIntegerOrderAction_apply_inclusion, endToEndP_apply,
    compP_homToHomP] at he
  exact Tate.homToHomP_injective p he

/-- The actual map lifting a localized polarized isomorphism preserves the
polarizations when the two ordinary presentations have the same positive
degree. -/
theorem tupleOfOrdinary_polarization_eq
    (e : HarrisKottwitzPrimeLocalTuple.PrimeToPIso (Dat := Dat) (P := P) (s := s) Xₚ Yₚ)
    (f : X.abelian ≅ Y.abelian)
    (hf : homToHomP (A := X.abelian) (B := Y.abelian) p f.hom = e.iso.hom)
    [Nonempty S] (hd : 0 < d)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (a : Spec (.of Ω) ⟶ S) :
    X.polarization = f.hom ≫ Y.polarization ≫ X.dualWitness.map P Y.dualWitness f.hom := by
  have he := e.polarization_eq
  change X.dualWitness.pullbackP P p Y.dualWitness e.iso.hom (homToHomP p Y.polarization) =
    e.scalar.val • homToHomP p X.polarization at he
  rw [← hf, DualWitness.pullbackP, DualWitness.dualP_homToHomP,
    compP_homToHomP, compP_homToHomP, Category.assoc] at he
  have he₀ := congrArg (homPToHom0 p X.abelian (X.dualWitness.dual P)) he
  simp only [homPToHom0_homToHomP, homPToHom0_smul] at he₀
  let mu := X.dualWitness.transportMap P f Y.dualWitness Y.polarization
  have hmu : X.dualWitness.IsPolarization P mu :=
    X.dualWitness.isPolarization_transportMap P f Y.dualWitness Y.polarization Y.polarized
  have hdeg : HasDegreeSquare mu d :=
    (hasDegreeSquare_iso_iff Y.polarization Y.polarized.1 f
      (X.dualWitness.mapIso P Y.dualWitness f) d).mpr Y.degree
  have hg : 0 < g := Nat.mul_pos Module.finrank_pos
    (pow_pos (lt_trans Nat.zero_lt_one D.rank_gt_one) 2)
  exact (X.dualWitness.eq_of_rational_multiple_of_hasDegreeSquare P X.dimension hg hd
    X.polarized hmu X.degree hdeg a he₀).symm

#print axioms tupleOfOrdinary
#print axioms ordinaryPullback_polarization
#print axioms compatibleIntegerOrderAction_pullback
#print axioms tupleOfOrdinary_pullback
#print axioms primeToPIsoOfOrdinary
#print axioms tupleOfOrdinary_intertwines
#print axioms tupleOfOrdinary_polarization_eq

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
