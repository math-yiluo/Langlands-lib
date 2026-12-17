import Langlands.Shimura.PEL.HarrisKottwitzTraitPosition
import Langlands.Shimura.PEL.HarrisKottwitzFibreAtP
import Langlands.Shimura.PEL.HarrisKottwitzMarkingFrames

/-! # Paired integral tuple frames over a prescribed Witt embedding -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open VirtualDatum

section Embedding
open KottwitzLocal
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {r : ℕ} (Z : FrobeniusExtension.{0} p r) (ι : Z.field.Carrier →+* FractionRing (WittVector p k))
  (fixed : ∀ z, z ∈ ι.range ↔ (WittVector.FractionRing.frobenius p k)^[r] z = z)

include fixed in
/-- The `r`-th power of Witt Frobenius fixes the image of the embedding. -/
theorem embedding_fixed :
    letI := ι.toAlgebra
    ∀ a : Z.field.Carrier, (WittVector.FractionRing.frobenius p k)^[r]
      (algebraMap Z.field.Carrier (FractionRing (WittVector p k)) a) =
        algebraMap Z.field.Carrier (FractionRing (WittVector p k)) a :=
  fun a => (fixed _).mp ⟨a, rfl⟩

include fixed in
/-- Elements fixed by the `r`-th power of Witt Frobenius come from the embedded field. -/
theorem embedding_descent :
    letI := ι.toAlgebra
    ∀ z, (WittVector.FractionRing.frobenius p k)^[r] z = z →
      ∃ a : Z.field.Carrier, algebraMap Z.field.Carrier (FractionRing (WittVector p k)) a = z :=
  fun z hz => RingHom.mem_range.mp ((fixed z).mpr hz)

end Embedding

section Pairing
attribute [local instance] invF invF' periodFraction periodDVR
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k]
open NumberField IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped Langlands.PrimeLocalIntegers KottwitzUnramified.PadicCharts
open Global.AdelicFunctoriality KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L₀ : Type} [Field L₀] [NumberField L₀] [IsCMField L₀]
  [Algebra.IsQuadraticExtension ℚ L₀] [Algebra L₀ K] {τ₀ : L₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L₀ K) τ₀)}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p}
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  (r : ResidueField (geometricIntegers p) →+* k)
  [Algebra (PrimeLocalIntegers p) k] [Infinite k]
variable {P : Prerequisites.{0}} {f : PrimeLocalRingOfIntegers K p →+* k}
  (X : HarrisKottwitzPrimeLocalTuple Dat P (Spec.map (CommRingCat.ofHom f)))
  (Δ : VirtualDieudonne p k)
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "M" => Δ.realization.obj (X.abelian.pDivisibleGroup p)
open HarrisKottwitzPrimeLocalTuple
variable {m : ℕ} (U : FrobeniusExtension.{0} p m)
private local instance (Z : PadicField.{0} p) : CharZero Z.Carrier :=
  Algebra.charZero_of_charZero (Padic p) Z.Carrier
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "μ" => homPToHom0 p _ _ X.polarization
variable [Algebra U.field.Carrier (FractionRing (WittVector p k))]
  [Algebra (virtualIntegers U) (FractionRing (WittVector p k))]
  [IsScalarTower (virtualIntegers U) U.field.Carrier (FractionRing (WittVector p k))]
  {I : Type} [Fintype I] [DecidableEq I]
local notation "V" => (J ⊗[ℚ] A)

omit [IsCMField K] in
/-- Evaluating one vector of `tupleFrame` on the Weil-dual operator applied
to another gives the Harris alternating PEL form of the coordinates, up to
the normalizing Witt unit of the period form. -/
theorem tupleFrame_pairing (B : GeometricChart c θ) (R : Dat.CompletedOrderChart)
    (hu : IsUnramifiedAt (rationalPrimePlace p) K) (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (b : Module.Basis I W (M).X)
    (i : (X.dualWitness.dual P).pDivisibleGroup p ≅ (X.abelian.pDivisibleGroup p).dual Δ.exactness)
    (hi : IsWeilDual X.abelian X.dualWitness Δ i)
    (halt : AlternatingFrame (Δ := Δ) i μ)
    (u : End0 X.abelian) (hc : ∀ a, Commute u (X.rationalAction a))
    (hf : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = r (cmResidueEmbedding θ C.distinguishedEmbedding x))
    (hk : letI := ZMod.algebra k p; Algebra.IsAlgebraic (ZMod p) k)
    (hJ : ∀ a : J, (σ)^[m] (algebraMap J L a) = algebraMap J L a)
    (hfix : ∀ z, (σ)^[m] z = z → ∃ a : J, algebraMap J L a = z)
    (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔ algebraMap J L a ∈ (algebraMap W L).range)
    (hb : ∀ j, (M).rationalFrobenius^[m] (b.baseChange L j) =
      Δ.pull p k X.abelian X.abelian u.asHom (b.baseChange L j))
    (hm : 0 < m) (s : (PrimeLocalIntegers p)ˣ)
    (hs : X.dualWitness.rationalPullback P X.dualWitness u.asHom μ =
      (virtualMultiplier m s : ℚ) • μ)
    (hbase : ∀ a : ℚ_[p], algebraMap J L (algebraMap ℚ_[p] J a) =
      DieudonneModule.padicToWittFraction p k a)
    (he : ∀ z, algebraMap J L (U.frobenius z) = σ (algebraMap J L z)) (x y : V) :
    ((tupleFrame r X Δ U B R hu Kp b i hi halt u hc hf hk hJ hfix hint hb hm s hs hbase he).frame
        x).val (frameOperator (Δ := Δ) i μ
          ((tupleFrame r X Δ U B R hu Kp b i hi halt u hc hf hk hJ hfix hint hb hm s hs hbase
            he).frame y).val) =
      ((Units.map (algebraMap W L).toMonoidHom (periodUnit m hm (wittMultiplier k s)) : Lˣ) : L) *
        algebraMap J L (D.harrisHodgePELFormBaseChange C J x y) := by
  let h := normalizedPeriodForm Δ i μ u m hm s hJ hi hs hfix
  let G := Classical.choice h.1
  let e := tupleIsometry r X Δ U B R hu Kp b i hi halt u hc hf hk hJ hfix hint hb
    (periodUnit m hm (wittMultiplier k s)) G
  have h₁ := G.eval (e.val.frame x) (e.val.frame y)
  rw [e.val.pairing] at h₁
  exact h₁

end Pairing

section Coherent
attribute [local instance] invF invF' periodFraction periodDVR
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k]
open NumberField IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped Langlands.PrimeLocalIntegers KottwitzUnramified.PadicCharts
open Global.AdelicFunctoriality KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L₀ : Type} [Field L₀] [NumberField L₀] [IsCMField L₀]
  [Algebra.IsQuadraticExtension ℚ L₀] [Algebra L₀ K] {τ₀ : L₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L₀ K) τ₀)}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p}
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  (r : ResidueField (geometricIntegers p) →+* k)
  [Algebra (PrimeLocalIntegers p) k] [Infinite k]
variable {P : Prerequisites.{0}} {f : PrimeLocalRingOfIntegers K p →+* k}
  (X : HarrisKottwitzPrimeLocalTuple Dat P (Spec.map (CommRingCat.ofHom f)))
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
open HarrisKottwitzPrimeLocalTuple
variable {m : ℕ} (U : FrobeniusExtension.{0} p m)
private local instance coherentCharZero (Z : PadicField.{0} p) : CharZero Z.Carrier :=
  Algebra.charZero_of_charZero (Padic p) Z.Carrier
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
local notation "μ" => homPToHom0 p _ _ X.polarization
variable (d : VirtualDieudonne.FiniteSource p k) (w : d.D.CoherentDual)
  (ι : U.field.Carrier →+* FractionRing (WittVector p k))
  (scalars : ∀ a : ℚ_[p], ι (algebraMap ℚ_[p] U.field.Carrier a) =
    DieudonneModule.padicToWittFraction p k a)
  (sigma : ∀ a, ι (U.frobenius a) = WittVector.FractionRing.frobenius p k (ι a))
  (fixed : ∀ z, z ∈ ι.range ↔ (WittVector.FractionRing.frobenius p k)^[m] z = z)
  {I : Type} [Fintype I] [DecidableEq I]
local notation "M" => d.data.realization.obj (X.abelian.pDivisibleGroup p)

include scalars sigma in
/-- From coherent finite Cartier duality and a period basis, obtain a virtual
frame for the tuple whose coefficient field acts through an arbitrary embedding
`ι` compatible with the `p`-adic scalars and the Frobenius and with image the
fixed field of the period power of the Witt Frobenius, together with the
pairing identity of `tupleFrame_pairing` for the Weil tower identification. -/
def coherentEmbeddedFrame (B : GeometricChart c θ) (R : Dat.CompletedOrderChart)
    (hu : IsUnramifiedAt (rationalPrimePlace p) K) (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (b : Module.Basis I W (M).X)
    (u : End0 X.abelian) (hc : ∀ a, Commute u (X.rationalAction a))
    (hf : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = r (cmResidueEmbedding θ C.distinguishedEmbedding x))
    (hk : letI := ZMod.algebra k p; Algebra.IsAlgebraic (ZMod p) k)
    (hb : ∀ j, (M).rationalFrobenius^[m] (b.baseChange L j) =
      d.data.pull p k X.abelian X.abelian u.asHom (b.baseChange L j))
    (hm : 0 < m) (s : (PrimeLocalIntegers p)ˣ)
    (hs : X.dualWitness.rationalPullback P X.dualWitness u.asHom μ =
      (virtualMultiplier m s : ℚ) • μ) :
    letI := ι.toAlgebra
    {F : TupleFrame X (d.withDual w) U u (embedding_fixed U ι fixed) //
      ∀ x y : U.field.Carrier ⊗[ℚ] A,
        (F.frame x).val (frameOperator (Δ := d.withDual w)
          (weilTowerIso P X.dualWitness (d.withDual w)) μ (F.frame y).val) =
        ((Units.map (algebraMap W L).toMonoidHom (periodUnit m hm (wittMultiplier k s)) : Lˣ) : L) *
          ι (D.harrisHodgePELFormBaseChange C U.field.Carrier x y)} := by
  letI := ι.toAlgebra
  letI : Algebra O L := Algebra.compHom L (algebraMap O J)
  letI : IsScalarTower O J L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have halt := alternatingFrame_of_coherent P X.dualWitness d w μ (by
    let z := X.polarizationNumerator
    exact ⟨z.denominator, z.numerator, z.denominator_pos, z.isPolarization, z.rational_eq⟩)
  exact ⟨tupleFrame r X (d.withDual w) U B R hu Kp b (weilTowerIso P X.dualWitness (d.withDual w))
      (isWeilDual_weilTowerIso P X.dualWitness (d.withDual w)) halt u hc hf hk
      (embedding_fixed U ι fixed) (embedding_descent U ι fixed) (periodInteger_iff U ι scalars)
      hb hm s hs scalars sigma,
    tupleFrame_pairing r X (d.withDual w) U B R hu Kp b
      (weilTowerIso P X.dualWitness (d.withDual w))
      (isWeilDual_weilTowerIso P X.dualWitness (d.withDual w)) halt u hc hf hk
      (embedding_fixed U ι fixed) (embedding_descent U ι fixed) (periodInteger_iff U ι scalars)
      hb hm s hs scalars sigma⟩

end Coherent

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

/-! ### The trait fixed point over a prescribed embedding -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricResidueChar
  FixedTuple.traitResidueRingChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

local notation "κ" => LocalResidueClosure v.1
open HarrisKottwitzPrimeLocalTuple

variable {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p}
    {RW : IntegralRepresentation Dat P hAway compatibility W} {a b : W ⟶ U} {m : ℕ}
    {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a b (traitGeometricFrobenius v m) y)

local notation "k₀" => ResidueField (CMIntegralTraitRing v.1)
local notation "e₀" => FiniteField.frobeniusExponent k₀
local notation "u₀" => t.virtualIso.tupleIso.scalar

namespace CrystalPeriod
open KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open IsDedekindDomain.HeightOneSpectrum VirtualDatum
private local instance : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed k₀
private local instance (Z : PadicField.{0} p) : CharZero Z.Carrier :=
  Algebra.charZero_of_charZero (Padic p) Z.Carrier

omit [IsTotallyComplex K] [IsCMField K] in
private theorem traitResidueAlgebraic :
    letI := ZMod.algebra κ p; Algebra.IsAlgebraic (ZMod p) κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : CharP k₀ p := Eq.mp (congrArg (CharP k₀) (FixedTuple.traitResidueRingChar (v := v)))
    (ringChar.charP k₀)
  let : Algebra (ZMod p) k₀ := ZMod.algebra k₀ p
  let : Algebra (ZMod p) κ := ZMod.algebra κ p
  let : Module.Finite (ZMod p) k₀ := Module.Finite.of_finite
  exact Algebra.IsAlgebraic.trans (ZMod p) k₀ κ

variable {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p}
    (d : VirtualDieudonne.FiniteSource p (LocalResidueClosure v.1)) (w : d.D.CoherentDual)
    (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (Z : FrobeniusExtension.{0} p r)
    (hr : r = FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * m)
    (ι : Z.field.Carrier →+* FractionRing (WittVector p (LocalResidueClosure v.1)))
    (scalars : ∀ a : ℚ_[p], ι (algebraMap ℚ_[p] Z.field.Carrier a) =
      DieudonneModule.padicToWittFraction p (LocalResidueClosure v.1) a)
    (sigma : ∀ a, ι (Z.frobenius a) =
      WittVector.FractionRing.frobenius p (LocalResidueClosure v.1) (ι a))
    (fixed : ∀ z, z ∈ ι.range ↔
      (WittVector.FractionRing.frobenius p (LocalResidueClosure v.1))^[r] z = z)

omit [IsCMField K] in
include t hm hr in
/-- The prescribed degree of the coefficient field is positive. -/
theorem trait_period_pos : 0 < r := by
  subst hr
  exact (traitVirtualTwist t hm).period_pos

/-- The Witt unit of the period form at the multiplier of the trait Frobenius
gives the normalizing scale of the trait frame. -/
def traitCrystalScale : (FractionRing (WittVector p κ))ˣ :=
  Units.map (algebraMap (WittVector p κ) (FractionRing (WittVector p κ))).toMonoidHom
    (periodUnit r (trait_period_pos t hm hr) (wittMultiplier κ u₀))

/-- The actual trait Frobenius, viewed on the abelian scheme of `traitTuple`.
This records the definitional identification with the representative once,
so that projections of the integral frame have matching source types. -/
abbrev traitTupleFrobenius : End0 (traitTuple t).abelian := t.traitFrobenius

include hm hv Kp scalars sigma in
/-- Integral coordinates for the crystalline realization of the trait fixed
tuple and its actual trait Frobenius, over a coefficient field of the geometric
period embedded into the Witt fraction field by an arbitrary embedding that
is compatible with the `p`-adic scalars and the Frobenius and whose image is
the fixed field of the period power of the Witt Frobenius, together with its
pairing identity. Through the Weil tower identification the frame carries
the Harris form with the scale `traitCrystalScale`. -/
def traitCrystalPairedFrame (B : GeometricChart c θ)
    (hu : IsUnramifiedAt (rationalPrimePlace p) K) :
    letI := ι.toAlgebra
    {F : TupleFrame (traitTuple t) (d.withDual w) Z (traitTupleFrobenius t) (embedding_fixed Z ι fixed) //
      ∀ x y : Z.field.Carrier ⊗[ℚ] A,
        (F.frame x).val (frameOperator (Δ := d.withDual w)
          (weilTowerIso P (traitTuple t).dualWitness (d.withDual w))
          (homPToHom0 p _ _ (traitTuple t).polarization) (F.frame y).val) =
        (traitCrystalScale t hm hr : FractionRing (WittVector p κ)) *
          ι (D.harrisHodgePELFormBaseChange C Z.field.Carrier x y)} := by
  subst hr
  letI : Algebra (PrimeLocalIntegers p) κ := ((traitReduction v).comp
    (algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p))).toAlgebra
  have hf := (exists_traitReduction v θ C.distinguishedEmbedding hv).choose_spec
  have hbasis := (traitVirtualTwist t hm).exists_periodBasis d (Module.finBasis _ _)
  let b := hbasis.choose
  have hb : (traitVirtualTwist t hm).PeriodBasis d b := hbasis.choose_spec
  unfold VirtualTwist.PeriodBasis at hb
  rw [traitVirtualTwist_frobenius] at hb
  have hs : (traitTuple t).dualWitness.rationalPullback P (traitTuple t).dualWitness
      t.traitFrobenius.asHom (homPToHom0 p _ _ (traitTuple t).polarization) =
        (virtualMultiplier (e₀ * m) u₀ : ℚ) • homPToHom0 p _ _ (traitTuple t).polarization := by
    rw [virtualMultiplier_trait]
    exact t.traitFrobenius_polarization
  exact coherentEmbeddedFrame (exists_traitReduction v θ C.distinguishedEmbedding hv).choose
    (traitTuple t) Z d w ι scalars sigma fixed B (Dat.completedOrderChart c.charts) hu Kp b
    (traitTupleFrobenius t) t.traitFrobenius_commute hf (traitResidueAlgebraic (v := v)) hb
    (traitVirtualTwist t hm).period_pos u₀ hs

open KottwitzDual
open scoped KottwitzLocal

variable [Module.Finite ℚ A]

variable (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction
      (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    {r' : ℕ} (Z₀ : VirtualDatum C P v r') {δ : T.ExtensionPoints}
    (crystal : CrystalComparison T.extension Z₀ (fixedPointDieudonne v) δ)

include hm hv Kp in
/-- The trait frame of the fixed tuple over the field of a local test, at the
Witt embedding of a crystalline comparison for the primitive coherent virtual
Dieudonné theory. -/
def markingTupleFrame :
    letI := crystal.ι.toAlgebra
    TupleFrame (traitTuple t) (fixedPointDieudonne v) T.extension (traitTupleFrobenius t)
      (embedding_fixed T.extension crystal.ι crystal.fixed) :=
  (traitCrystalPairedFrame t (VirtualDieudonne.primitiveSource p κ)
    (VirtualDieudonne.primitiveSource_coherentDual p κ).some hm hv Kp T.extension
    (traitCMTriple_period (C := C) (m := m) c T hv) crystal.ι crystal.scalars crystal.sigma
    crystal.fixed T.geometric T.cmUnramified).1

set_option linter.unusedSectionVars false in
omit [IsCMField K] in
/-- The pairing identity of `markingTupleFrame` with the embedding of the
crystalline comparison. -/
theorem markingTupleFrame_pairing (x y : T.extension.field.Carrier ⊗[ℚ] A) :
    letI := crystal.ι.toAlgebra
    ((markingTupleFrame t hm hv Kp T Z₀ crystal).frame x).val
      (frameOperator (Δ := fixedPointDieudonne v)
        (weilTowerIso P (traitTuple t).dualWitness (fixedPointDieudonne v))
        (homPToHom0 p _ _ (traitTuple t).polarization)
        ((markingTupleFrame t hm hv Kp T Z₀ crystal).frame y).val) =
      (traitCrystalScale t hm (traitCMTriple_period (C := C) (m := m) c T hv) :
          FractionRing (WittVector p κ)) *
        crystal.ι (D.harrisHodgePELFormBaseChange C T.extension.field.Carrier x y) :=
  (traitCrystalPairedFrame t (VirtualDieudonne.primitiveSource p κ)
    (VirtualDieudonne.primitiveSource_coherentDual p κ).some hm hv Kp T.extension
    (traitCMTriple_period (C := C) (m := m) c T hv) crystal.ι crystal.scalars crystal.sigma
    crystal.fixed T.geometric T.cmUnramified).2 x y

omit [IsCMField K] in
/-- `markingTupleFrame` admits a Weil dual identification and a nonzero scale
for which its frame satisfies the pairing identity of a crystalline frame with
the embedding of the crystalline comparison. -/
theorem markingTupleFrame_paired :
    letI := crystal.ι.toAlgebra
    ∃ (i : ((traitTuple t).dualWitness.dual P).pDivisibleGroup p ≅
          ((traitTuple t).abelian.pDivisibleGroup p).dual (fixedPointDieudonne v).exactness)
      (_ : IsWeilDual (traitTuple t).abelian (traitTuple t).dualWitness (fixedPointDieudonne v) i)
      (scale : (FractionRing (WittVector p κ))ˣ),
      ∀ x y : T.extension.field.Carrier ⊗[ℚ] A,
        ((markingTupleFrame t hm hv Kp T Z₀ crystal).frame x).val
          (frameOperator (Δ := fixedPointDieudonne v) i
            (homPToHom0 p _ _ (traitTuple t).polarization)
            ((markingTupleFrame t hm hv Kp T Z₀ crystal).frame y).val) =
          (scale : FractionRing (WittVector p κ)) *
            crystal.ι (D.harrisHodgePELFormBaseChange C T.extension.field.Carrier x y) :=
  ⟨weilTowerIso P (traitTuple t).dualWitness (fixedPointDieudonne v),
    isWeilDual_weilTowerIso P (traitTuple t).dualWitness (fixedPointDieudonne v),
    traitCrystalScale t hm (traitCMTriple_period (C := C) (m := m) c T hv),
    markingTupleFrame_pairing t hm hv Kp T Z₀ crystal⟩

end CrystalPeriod
end Langlands.Shimura.PEL.KottwitzPointCount
