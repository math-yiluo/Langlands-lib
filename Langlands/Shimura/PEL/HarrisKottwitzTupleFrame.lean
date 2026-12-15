import Langlands.Shimura.PEL.HarrisKottwitzTupleIsometry
import Langlands.Shimura.PEL.HarrisKottwitzPeriodNormalization

/-! # Integral virtual frames of Harris tuples -/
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
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k]
open NumberField IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped TensorProduct Langlands.PrimeLocalIntegers KottwitzUnramified.PadicCharts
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
local notation "S" => Module.Dual L (M).RationalSpace
local notation "F" => crystalF M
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

/-- A virtual point with integral coordinates, retaining the action and
Frobenius identities on the very same lattice. -/
structure TupleFrame (u : End0 X.abelian)
    (hJ : ∀ a : J, (σ)^[m] (algebraMap J L a) = algebraMap J L a) where
  point : D.rationalInvolution.Points J
  comparison : IsVirtualFrame (C := C) U X.abelian X.dualWitness Δ point X.rationalAction u μ
  frame : V ≃ₗ[J] fixedDual F (Δ.pull p k X.abelian X.abelian u.asHom) m hJ
  left : ∀ a x, (frame ((1 ⊗ₜ[ℚ] a) * x)).val =
    (frame x).val.comp (Δ.pull p k X.abelian X.abelian (X.rationalAction a).asHom)
  phi : ∀ x, (frame (virtualPhi U point x)).val = dualF F (frame x).val
  integral : ∀ x, x ∈ periodReference U Dat ↔
    ∀ z : (M).X, (frame x).val (1 ⊗ₜ[W] z) ∈ (algebraMap W L).range

/-- Construct the point and its integral period coordinates from a Witt period
basis, a polarized period endomorphism and an alternating Weil frame. -/
def tupleFrame (B : GeometricChart c θ) (R : Dat.CompletedOrderChart)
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
    (hs : X.dualWitness.rationalPullback P X.dualWitness u.asHom μ = (virtualMultiplier m s : ℚ) • μ)
    (hbase : ∀ a : ℚ_[p], algebraMap J L (algebraMap ℚ_[p] J a) = DieudonneModule.padicToWittFraction p k a)
    (he : ∀ z, algebraMap J L (U.frobenius z) = σ (algebraMap J L z)) : TupleFrame X Δ U u hJ := by
  let d := periodUnit m hm (wittMultiplier k s)
  let h := normalizedPeriodForm Δ i μ u m hm s hJ hi hs hfix
  let G := Classical.choice h.1
  let a := h.2.choose
  have ha := h.2.choose_spec
  let e := tupleIsometry r X Δ U B R hu Kp b i hi halt u hc hf hk hJ hfix hint hb d G
  have hπ : Function.Commute F (Δ.pull p k X.abelian X.abelian u.asHom) :=
    Δ.realization.rationalMap_intertwines (virtualTowerMap p k (X := X.abelian) (Y := X.abelian) u.asHom)
  have hact := (periodPullOfAction Δ X.rationalAction.toRingHom u hc).frobenius
  have hF : ∀ l : S, F (frameOperator (Δ := Δ) i μ l) =
      (p : L) • frameOperator (Δ := Δ) i μ (dualF F l) := fun l =>
    frameOperator_frobenius (Δ := Δ) i μ l (dualF F l) (dualF_eval F l)
  refine ⟨(e.val.operator hπ he hact hF a ha.1 ha.2).point, ?_, e.val.frame, e.val.left, ?_, ?_⟩
  · exact PeriodIsometry.isVirtualFrame (C := C) (Δ := Δ) X.rationalAction u μ i hi hbase he hJ hfix
      (span_fixedDual F _ m hJ (b.baseChange L) hb) hπ hact hF _ a ha.1 ha.2 G e.val
  · intro x
    exact congrArg Subtype.val (e.val.frame_phi hπ he hact hF a ha.1 ha.2 x)
  · intro x
    exact (e.property x).symm.trans (mem_crystalLattice M _ m hJ b hb hfix hint _)

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
