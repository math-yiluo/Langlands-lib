import Langlands.Shimura.PEL.HarrisKottwitzMarkingPositionStatement
import Langlands.Shimura.PEL.HarrisKottwitzTupleRank
import Langlands.Shimura.PEL.HarrisKottwitzReferenceShift

/-! # The binary position at a prescribed residue shift -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF' periodFraction periodDVR
open VirtualDatum

section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
open NumberField IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped TensorProduct Langlands.PrimeLocalIntegers KottwitzUnramified.PadicCharts
open Global.AdelicFunctoriality KottwitzDual KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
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
variable {P : Prerequisites.{0}} {f : PrimeLocalRingOfIntegers K p →+* k}
  {X : HarrisKottwitzPrimeLocalTuple Dat P (Spec.map (CommRingCat.ofHom f))}
  {Δ : VirtualDieudonne p k}
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "M" => Δ.realization.obj (X.abelian.pDivisibleGroup p)
open HarrisKottwitzPrimeLocalTuple
private local instance (Z : PadicField.{0} p) : CharZero Z.Carrier :=
  Algebra.charZero_of_charZero (Padic p) Z.Carrier
open scoped KottwitzLocal
variable [Module.Finite ℚ A] [IsCMField K] {j : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)
variable [IsAlgClosed k] [Infinite k] [Algebra (PrimeLocalIntegers p) k]
    {u : End0 X.abelian}
    [Algebra T.extension.field.Carrier (FractionRing (WittVector p k))]
    [Algebra (virtualIntegers T.extension) (FractionRing (WittVector p k))]
    [IsScalarTower (virtualIntegers T.extension) T.extension.field.Carrier (FractionRing (WittVector p k))]
    {hJ : ∀ a : T.extension.field.Carrier, (WittVector.FractionRing.frobenius p k)^[localDegree p θ C.hodgeFunction * j]
      (algebraMap T.extension.field.Carrier (FractionRing (WittVector p k)) a) =
        algebraMap T.extension.field.Carrier (FractionRing (WittVector p k)) a}
    (B : TupleFrame X Δ T.extension u hJ)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)
    (r₀ : ResidueField (geometricIntegers p) →+* k)
    {I : Type} [Fintype I] [DecidableEq I]
    (b : Module.Basis I (WittVector p k) (Δ.realization.obj (X.abelian.pDivisibleGroup p)).X)
local notation "J" => T.extension.field.Carrier
local notation "O" => virtualIntegers T.extension
local notation "m" => localDegree p θ C.hodgeFunction * j
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "π" => Δ.pull p k X.abelian X.abelian u.asHom

include he in
/-- The two scalar rules for the consecutive reductions only need the residue
comparison at the given shift. -/
private theorem positionAtShift
    (hfix : ∀ z, (σ)^[m] z = z → ∃ a : J, algebraMap J L a = z)
    (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔ algebraMap J L a ∈ (algebraMap W L).range)
    (hb : ∀ i, (M).rationalFrobenius^[m] (b.baseChange L i) = (π) (b.baseChange L i))
    (hf : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = r₀ (cmResidueEmbedding θ C.distinguishedEmbedding x))
    (s : ℕ) (hs : ∀ x : O, geometricPeriodReduction T.extension r₀
      ((integerFrob T.extension)^[s] x) = periodReduction hint x) :
    ∃ pos : BinaryPosition T ((T.twist)^[s] B.point), ∀ i, pos.count i = C.hodgeFunction i := by
  let G := referenceGenerator Kp
  have h := MatrixBounds.twist_iterate T s (δ := B.point) (B.matrixBounds T Kp he)
  obtain ⟨P₀⟩ := MatrixBounds.position (T := T) (δ := (T.twist)^[s] B.point) h
  refine ⟨P₀, fun i => ?_⟩
  rw [← P₀.rank r₀ h i]
  refine B.multiplier_rank b T.geometric r₀ (G.completedChart c Kp he) T.cmUnramified hfix hint hb
    (G.shiftedReduction T r₀ Kp s he) (G.shiftedReduction T r₀ Kp (s+1) he)
    ((periodReduction hint).comp (integerFrob T.extension))
    (G.shifted_span T r₀ Kp he s) (G.shifted_span T r₀ Kp he (s+1)) ?_ ?_ _
    (G.shifted_phi T r₀ Kp he s (δ := B.point) h) (G.shifted_left T r₀ Kp he s) hf i
  · intro a x
    rw [G.shifted_smul, ← hs a]
    rfl
  · intro a x
    rw [G.shifted_smul, Function.iterate_succ_apply, RingHom.comp_apply, ← hs]
    rfl

end

open Langlands.Global Langlands.PrimeLocalIntegers Langlands.GaloisRepresentation
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open KottwitzLocal KottwitzUnramified IsLocalRing

set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 300000

/-- The crystalline comparison selects the shift, and a geometric period
basis computes the ranks in those coordinates. -/
theorem markingPosition : MarkingPositionStatement := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D L _ _ _ _ _ τ₀ C p _ P v
    Dat h hAway compatibility U W RW a b m y t _ c θ T hm hv Kp he Z₀ δ crystal Δ
  classical
  let : IsAlgClosed (LocalResidueClosure v.1) := by
    let := placeClosedResidueAlgebra v.1
    let := placeClosedResidue_isAlgClosure v.1
    exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  let : CharZero T.extension.field.Carrier :=
    Algebra.charZero_of_charZero (Padic p) T.extension.field.Carrier
  let := Δ.charP
  let := Δ.perfect
  let := crystal.ι.toAlgebra
  let : Algebra (virtualIntegers T.extension) (FractionRing (WittVector p (LocalResidueClosure v.1))) :=
    Algebra.compHom _ (algebraMap (virtualIntegers T.extension) T.extension.field.Carrier)
  let : IsScalarTower (virtualIntegers T.extension) T.extension.field.Carrier
      (FractionRing (WittVector p (LocalResidueClosure v.1))) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra (PrimeLocalIntegers p) (LocalResidueClosure v.1) := ((traitReduction v).comp
    (algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p))).toAlgebra
  intro B
  let r := (exists_traitReduction v θ C.distinguishedEmbedding hv).choose
  have hf := (exists_traitReduction v θ C.distinguishedEmbedding hv).choose_spec
  let d := VirtualDieudonne.primitiveSource p (LocalResidueClosure v.1)
  have h := (traitVirtualTwist t hm).exists_periodBasis d (Module.finBasis _ _)
  let b := h.choose
  have hb : (traitVirtualTwist t hm).PeriodBasis d b := h.choose_spec
  unfold VirtualTwist.PeriodBasis at hb
  rw [traitVirtualTwist_frobenius] at hb
  refine positionAtShift T B Kp he r b (fun z hz => (crystal.fixed z).mpr hz)
    (periodInteger_iff T.extension crystal.ι crystal.scalars) ?_ hf _
    (markingShift_spec c T hv Z₀ Δ crystal)
  rw [traitCMTriple_period (C := C) (m := m) c T hv]
  exact hb

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
