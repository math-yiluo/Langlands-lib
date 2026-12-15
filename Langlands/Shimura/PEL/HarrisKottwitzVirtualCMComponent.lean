import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittCharacter
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCrystalOrder
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPRational

/-! # Frobenius order on a CM component of the geometric special fibre -/
noncomputable section
open NumberField IsLocalRing AlgebraicGeometry CategoryTheory
open scoped Classical NumberField
open Langlands.AbelianScheme Langlands.Global
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount.WittQuadratic
open CrystalPeriod VirtualForms

variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E]
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {M : Type} [Field M] [NumberField M] [IsCMField M] [Algebra K M] [Module.Finite K M]
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {θ : ℂ ≃+* PadicAlgCl p} {C : WittClosure p k} {r : ℕ} {g : M}
    (Q : WittQuadratic C θ.toRingHom τ₀) (T : VirtualCMModel θ r g)
    [Algebra (ResidueField T.trait.R) k] (Δ : VirtualDieudonne p k)
local notation "Φ" => harrisCMSection E (algebraMap L K) τ₀
local notation "W" => WittVector p k
local notation "ι" => algebraMap W (FractionRing W)
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "xmap" => RingOfIntegers.mapRingHom ((algebraMap K M).comp (algebraMap L K))
local notation "s" => Spec.map (CommRingCat.ofHom (algebraMap (ResidueField T.trait.R) k))
local notation "α" => baseChangeOrderAction (s) T.trait.special T.trait.specialAction
local notation "B" => T.geometric k
local notation "N" => Δ.realization.obj ((B).pDivisibleGroup p)

/-- The generator acting by pullback on the geometric CM lattice. -/
def generatorAction :
    Module.End W (N).X :=
  crystalOrder Δ.realization (B) (α) ((xmap) Q.x)

local notation "f" => Q.generatorAction (K := K) T Δ

section
omit [NumberField K] [IsTotallyComplex K] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Module.Finite K M] [PerfectRing k p]

theorem pull_generator :
    Δ.pull p k (B) (B) (T.geometricAction k (algebraMap K M (algebraMap L K Q.x))).asHom =
      (f).baseChange (FractionRing W) := by
  change Δ.pull p k (B) (B) (T.geometricAction k (↑((xmap) Q.x) : M)).asHom = _
  rw [T.geometricAction_integral]
  exact Δ.pull_ofHom ((α) ((xmap) Q.x)).asHom

theorem generator_commutes (v : (N).X) : (f) ((N).F v) = (N).F ((f) v) :=
  let := Δ.perfect
  crystalOrder_commutes Δ.realization (B) (α) ((xmap) Q.x) v

theorem generator_quadratic : QuadraticOperator (f) Q.a Q.b := by
  let := Δ.perfect
  have hx := congrArg (xmap) Q.equation
  rw [map_add, map_sub, map_mul, map_pow, map_intCast, map_intCast, map_zero] at hx
  exact crystalOrder_quadratic Δ.realization (B) (α) hx Q.unit Q.sum Q.prod

end

theorem cmComponent_order (h : algebraMap (ResidueField T.trait.R) k = C.traitResidue T.trait)
    {c : W} (hs : (σ) c = Q.a) {I : Type} [Fintype I] [DecidableEq I]
    (u : Module.Basis I W ((f).eigenspace c)) (v : Module.Basis I W ((f).eigenspace Q.a)) :
    let φ := componentF (f) (Q.generator_commutes (K := K) T Δ) hs
    (frobeniusMatrix u v φ).det ≠ 0 ∧
      wittOrder p k (ι (frobeniusMatrix u v φ).det) = ↑(∑ τ, cmMultiplicity T.Φ (Φ τ)) := by
  exact crystalOrder_determinant Δ.realization (B) (α) Δ.cotangent
    (Q.generator_quadratic (K := K) T Δ) hs (Q.geometric_character E T h) u v

end Langlands.Shimura.PEL.KottwitzPointCount.WittQuadratic
