import Langlands.Shimura.PEL.HarrisKottwitzTupleImage

/-! # Ranks of right multipliers from the Harris determinant condition -/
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
set_option maxRecDepth 5000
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
variable {m : ℕ} {U : FrobeniusExtension.{0} p m}
private local instance (Z : PadicField.{0} p) : CharZero Z.Carrier :=
  Algebra.charZero_of_charZero (Padic p) Z.Carrier
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "μ" => homPToHom0 p _ _ X.polarization
variable [Algebra U.field.Carrier (FractionRing (WittVector p k))]
local notation "V" => (J ⊗[ℚ] A)
local notation "Λ" => periodReference U Dat
variable {u : End0 X.abelian}
    {hJ : ∀ a : U.field.Carrier, (WittVector.FractionRing.frobenius p k)^[m]
      (algebraMap U.field.Carrier (FractionRing (WittVector p k)) a) =
        algebraMap U.field.Carrier (FractionRing (WittVector p k)) a}
    (B : TupleFrame X Δ U u hJ)
variable [Algebra (virtualIntegers U) (FractionRing (WittVector p k))]
  [IsScalarTower (virtualIntegers U) U.field.Carrier (FractionRing (WittVector p k))]
  {I : Type} [Fintype I] [DecidableEq I]
  (b : Module.Basis I (WittVector p k) (Δ.realization.obj (X.abelian.pDivisibleGroup p)).X)
local notation "π" => Δ.pull p k X.abelian X.abelian u.asHom
local notation "D₀" => fixedDual F π m hJ
local notation "V₀" => ((K →+* ℂ) → Matrix (Fin n) (Fin n) k)
local notation "T" => Module.Dual k (M).FrobeniusQuotient
private local instance : RingHomSurjective (WittVector.frobeniusEquiv p k).toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).surjective⟩

open scoped Classical
variable [IsAlgClosed k] [Algebra (PrimeLocalIntegers p) k] [Infinite k]
  (Y : GeometricChart c θ) (r : ResidueField (geometricIntegers p) →+* k)
  (H : Dat.CompletedOrderChart) (hu : IsUnramifiedAt (rationalPrimePlace p) K)
local notation "a₀" => baseScalars (Spec.map (CommRingCat.ofHom f))
local notation "β" => tangentLieAction a₀ X.abelian Δ.realization Δ.cotangent X.action.toRingHom

/-- The extension of the tangent action to the split residue algebra. -/
def tupleTangentAction : V₀ →ₐ[k] Module.End k T := splitAction Y r H hu β

include hu in
theorem TupleFrame.multiplier_rank
    (hfix : ∀ z, (σ)^[m] z = z → ∃ a : J, algebraMap J L a = z)
    (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔ algebraMap J L a ∈ (algebraMap W L).range)
    (hb : ∀ j, (M).rationalFrobenius^[m] (b.baseChange L j) = (π) (b.baseChange L j))
    (q q' : Λ →+ V₀) (ρ : O →+* k)
    (hq : Submodule.span k (Set.range q) = ⊤) (hq' : Submodule.span k (Set.range q') = ⊤)
    (hs : ∀ (a : O) x, q (a • x) = periodReduction hint a • q x)
    (hs' : ∀ (a : O) x, q' (a • x) = ρ a • q' x)
    (d : V₀) (hm : ∀ x y : Λ, y.val = (p : J) • virtualPhi U B.point x.val → q y = q' x * d)
    (hl : ∀ (z : Dat.order) (x y : Λ), y.val = (1 ⊗ₜ[ℚ] (z : A)) * x.val →
      q y = orderReduction Y r H z * q x)
    (hf : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = r (cmResidueEmbedding θ C.distinguishedEmbedding x))
    (s : K →+* ℂ) : (d s).rank = C.hodgeFunction s := by
  let : NeZero n := ⟨(Nat.zero_lt_of_lt D.rank_gt_one).ne'⟩
  let : Module.Finite k T := Module.Finite.of_injective _ (boundaryCoordinates_injective M b)
  have hd : Fintype.card I = Module.finrank k V₀ := by
    rw [Module.finrank_eq_card_basis (orderReductionBasis Y r H hu),
      ← Module.finrank_eq_card_basis Dat.ratBasis, ← Module.finrank_eq_card_basis b,
      HarrisTaylor.harris_algebra_finrank D]
    exact Δ.realization.finrank_eq_height _ _ (X.abelian.pDivisibleGroup_hasHeight p X.dimension)
  have he : RightImage (tupleTangentAction (X := X) (Δ := Δ) Y r H hu) d := by
    refine B.rightImage b hfix hint hb hd q q' ρ hq hq' hs hs' d hm (orderReduction Y r H)
      (orderReduction_span Y r H hu) hl _ ?_
    intro z x v
    rw [tupleTangentAction, splitAction_reduction]
    exact tangentLieAction_apply a₀ X.abelian Δ.realization Δ.cotangent X.action.toRingHom z x v
  rw [← he.corner s 0]
  refine tangent_corner Y r H hu β f hf ?_ s 0
  intro z
  rw [tangentLieAction_det]
  exact fieldLieActionP_det X.abelian Dat f X.action X.determinant z

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
