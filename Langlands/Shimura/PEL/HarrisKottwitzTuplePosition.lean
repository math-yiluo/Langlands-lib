import Langlands.Shimura.PEL.HarrisKottwitzTupleRank
import Langlands.Shimura.PEL.HarrisKottwitzReferenceShift

/-! # The Hodge translate of a framed Harris tuple -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof
open scoped TensorProduct
open scoped Matrix
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3000
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF' periodFraction periodDVR
open VirtualDatum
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
local notation "S" => Module.Dual L (M).RationalSpace
local notation "F" => crystalF M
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

/-- A Frobenius shift of the point together with a binary position whose
multiplicities realize the given signature. -/
structure TupleFrame.SignaturePosition where
  shift : ℕ
  position : BinaryPosition T ((T.twist)^[shift] B.point)
  count : ∀ i, position.count i = C.hodgeFunction i

include he in
theorem TupleFrame.signaturePosition
    (hfix : ∀ z, (σ)^[m] z = z → ∃ a : J, algebraMap J L a = z)
    (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔ algebraMap J L a ∈ (algebraMap W L).range)
    (hb : ∀ i, (M).rationalFrobenius^[m] (b.baseChange L i) = (π) (b.baseChange L i))
    (hf : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = r₀ (cmResidueEmbedding θ C.distinguishedEmbedding x)) :
    Nonempty (TupleFrame.SignaturePosition T B) := by
  let G := referenceGenerator Kp
  obtain ⟨s,hs⟩ := exists_periodShift T.extension r₀ hint
  have h := MatrixBounds.twist_iterate T s (δ := B.point) (B.matrixBounds T Kp he)
  obtain ⟨P₀⟩ := MatrixBounds.position (T := T) (δ := (T.twist)^[s] B.point) h
  refine ⟨s, P₀, fun i => ?_⟩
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

include he in
theorem TupleFrame.hodgeTranslate
    (hfix : ∀ z, (σ)^[m] z = z → ∃ a : J, algebraMap J L a = z)
    (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔ algebraMap J L a ∈ (algebraMap W L).range)
    (hb : ∀ i, (M).rationalFrobenius^[m] (b.baseChange L i) = (π) (b.baseChange L i))
    (hf : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = r₀ (cmResidueEmbedding θ C.distinguishedEmbedding x)) :
    HasHodgeTranslate T B.point := by
  obtain ⟨P₀⟩ := B.signaturePosition T Kp he r₀ b hfix hint hb hf
  exact hasHodgeTranslate_of_iterate T P₀.shift (δ := B.point) (P₀.position.hodgeTranslate P₀.count)

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
