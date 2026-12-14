import Langlands.Shimura.PEL.HarrisKottwitzTangentLie
import Langlands.Shimura.PEL.HarrisKottwitzBoundaryAction
import Langlands.Shimura.PEL.HarrisKottwitzCrystalIntegralDual
import Langlands.AbelianScheme.PDivisibleGroupDieudonneRank

/-! # Cyclicity of the reduced dual for a Harris tuple -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof
open scoped TensorProduct
open scoped Matrix
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF'
open VirtualDatum
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k]
open NumberField IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped TensorProduct Langlands.PrimeLocalIntegers KottwitzUnramified.PadicCharts
open Global.AdelicFunctoriality KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L₀ : Type} [Field L₀] [NumberField L₀] [IsCMField L₀]
  [Algebra.IsQuadraticExtension ℚ L₀] {j : L₀ →+* K} {τ₀ : L₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  (r : ResidueField (geometricIntegers p) →+* k) (U : Dat.CompletedOrderChart)
  (hu : IsUnramifiedAt (rationalPrimePlace p) K)
  [Algebra (PrimeLocalIntegers p) k] [Infinite k]
variable {P : Prerequisites.{0}} {f : PrimeLocalRingOfIntegers K p →+* k}
  (X : HarrisKottwitzPrimeLocalTuple Dat P (Spec.map (CommRingCat.ofHom f)))
  (Δ : VirtualDieudonne p k)
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "M" => Δ.realization.obj (X.abelian.pDivisibleGroup p)
local notation "N" => Module.Dual W (M).X
local notation "S" => Module.Dual L (M).RationalSpace
local notation "a₀" => baseScalars (Spec.map (CommRingCat.ofHom f))
local notation "T" => Module.Dual k (M).FrobeniusQuotient
local notation "F" => crystalF M
private local instance : RingHomSurjective (WittVector.frobeniusEquiv p k).toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).surjective⟩

/-- The order on the integral contravariant module of the tuple, acting by pullback. -/
def tuplePull (z : Dat.order) : Module.End W (M).X :=
  Δ.integralPull (X.action z).asHom

omit [CharP k p] [PerfectRing k p] [IsAlgClosed k] [Algebra (PrimeLocalIntegers p) k] [Infinite k] in
theorem tuplePull_tmul (z : Dat.order) (v : (M).X) :
    Δ.pull p k X.abelian X.abelian (X.rationalAction z.val).asHom (1 ⊗ₜ[W] v) =
      1 ⊗ₜ[W] tuplePull X Δ z v := by
  rw [X.rationalAction_order]
  change Δ.pull p k _ _ (homPToHom0 p _ _ (X.action z).asHom) _ = _
  rw [Δ.pull_homP, LinearMap.baseChange_tmul]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] [Algebra (PrimeLocalIntegers p) k] [Infinite k] in
theorem tuplePull_card (b : Module.Basis I W (M).X) : Fintype.card I = 2 * Module.finrank k T := by
  rw [← Module.finrank_eq_card_basis b, ← (tangentLie X.abelian Δ.realization Δ.cotangent).finrank_eq,
    fieldLie_finrank X.abelian _ (HarrisTaylor.prescribedRelativeDimension_lieRank E X.abelian n X.dimension)]
  exact Δ.realization.finrank_eq_height _ _ (X.abelian.pDivisibleGroup_hasHeight p X.dimension)

include B r U hu in
/-- The tangent and dimension conditions of the tuple give a cyclic vector for
its reduced dual action in a compatible polarized period frame. -/
theorem tupleBoundaryGenerator (b : Module.Basis I W (M).X)
    (i : (X.dualWitness.dual P).pDivisibleGroup p ≅ (X.abelian.pDivisibleGroup p).dual Δ.exactness)
    {π : (M).RationalSpace →ₗ[L] (M).RationalSpace}
    (Q : PeriodPull A F π)
    (hQ : ∀ z, Q.pull z = Δ.pull p k X.abelian X.abelian (X.rationalAction z).asHom)
    (hf : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = r (cmResidueEmbedding θ C.distinguishedEmbedding x))
    (hF : let H := frameOperator (Δ := Δ) i (homPToHom0 p _ _ X.polarization)
          ∀ l : S, F (H l) = (p : L) • H (dualF F l))
    (had : let H := frameOperator (Δ := Δ) i (homPToHom0 p _ _ X.polarization)
           ∀ (z : Dat.order) (l : S), Q.pull z.val (H l) =
             H (l.comp (Q.pull (Dat.orderInvolution z).val))) :
    ∃ v : I → k, Submodule.span k (Set.range fun z => reducedPull M b (tuplePull X Δ z) *ᵥ v) = ⊤ := by
  refine boundaryGenerator M b B r U hu Q (tuplePull X Δ) ?_
    (integralFrameOperator (Δ := Δ) i X.polarization X.isPolarization)
    (frameOperator (Δ := Δ) i (homPToHom0 p _ _ X.polarization))
    (frameOperator_baseChange (Δ := Δ) i X.polarization X.isPolarization)
    hF had (tuplePull_card X Δ b)
    (tangentLieAction a₀ X.abelian Δ.realization Δ.cotangent X.action.toRingHom) ?_ f hf ?_
  · intro z v
    rw [hQ, tuplePull_tmul]
  · exact tangentLieAction_apply a₀ X.abelian Δ.realization Δ.cotangent X.action.toRingHom
  · intro z
    rw [tangentLieAction_det]
    exact fieldLieActionP_det X.abelian Dat f X.action X.determinant z

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
