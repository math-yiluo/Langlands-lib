import Langlands.Global.GeneralLinearResidualBlockSwapLocalHecke
import Langlands.Global.GeneralLinearResidualTwoBlockLocalSpectrum
import Langlands.Global.AdelicLocalInclusion

/-! # Local sections of an adelic two-block family -/

noncomputable section

open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p isIwasawaCompact_p_blockIndex
  relativeBlockParameter)
variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
open CompletionPadic (padicField)
open Correspondence (sphericalSubgroup)
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    TopologicalSpace (FiniteLocalGL F n p) :=
  (padicField p).canonicalGeneralLinearTopology n
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    IsTopologicalGroup (FiniteLocalGL F n p) :=
  (padicField p).canonicalGeneralLinearTopologicalGroup n

variable (v : Langlands.Global.FinitePlace F)
local notation "m" => (r + t + 1)
local notation "L" => FiniteLocalGL F N v
local notation "k" => padicField v
local notation "hGL" => isConnectedReductive_generalLinear F (Fin N)
local notation "hI₀" => isIwasawaCompact_p_blockIndex F N B
local notation "σ" => canonicalL2LocalAction F m v
local notation "ins" => MonoidHom.comp (ofPlace F G (Sum.inr v))
    (MulEquiv.toMonoidHom (MulEquiv.symm (GroupScheme.GeneralLinear.affinePointsEquiv (Fin N) 𝕜
      (placeCompletion F (Sum.inr v)))))
local notation:max "tw" ψ:max z:max => IsIwasawaCompact.parameterTwist hI₀ ψ (z • blockSwapLineFamilyParameter F r t)

/-- Spherical section equations at adeles with trivial component at the chosen place. -/
def HasBlockSwapLocalSections (ψ : A → ℂ)
    (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) (q : ℝ) : Prop :=
  ∃ R : ℝ, ∀ z : ℂ, R < z.re → ∀ g : A, atPlace F G (Sum.inr v) g = 1 →
    IsTwoBlockLineSection r t a q z k (fun h => tw ψ z (g * (ins) h))

private theorem factor_at_place (g : A) :
    ∃ (g₀ : A) (x : L), atPlace F G (Sum.inr v) g₀ = 1 ∧ g = g₀ * (ins) x := by
  let w : Place F := Sum.inr v
  let y := atPlace F G w g
  let e := GroupScheme.GeneralLinear.affinePointsEquiv (Fin N) 𝕜 (placeCompletion F w)
  refine ⟨g * (ofPlace F G w y)⁻¹, e y, ?_, ?_⟩
  · rw [map_mul, map_inv, atPlace_ofPlace_same]
    exact (mul_inv_cancel y)
  · change g = g * (ofPlace F G w y)⁻¹ * ofPlace F G w (e.symm (e y))
    rw [e.symm_apply_apply, inv_mul_cancel_right]

variable {ψ : AdelicGroupPoints F (groupScheme (Fin (r + t + 2)) (CommRingCat.of F)) → ℂ} {a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ} {q : ℝ}

theorem HasBlockSwapLocalSections.localHeckeScalar
    (hs : HasBlockSwapLocalSections F r t v ψ a q) :
    HasBlockSwapLocalHeckeScalar F r t v ψ a q := by
  obtain ⟨R, hs⟩ := hs
  intro j
  refine ⟨R, fun z hz g => ?_⟩
  obtain ⟨g₀, x, hg₀, rfl⟩ := factor_at_place F r t v g
  have hb := IsTwoBlockLineSection.eigenfunction r t a q z k (hs z hz g₀ hg₀)
  have he (h : L) : g₀ * (ins) x * (ins) h = g₀ * (ins) (x * h) := by rw [map_mul, mul_assoc]
  constructor
  · intro u h
    dsimp only
    rw [he, he, ← mul_assoc x]
    exact hb.1 (x * h) ⟨u.val, u.property⟩
  · simpa only [he] using hb.standard x j

theorem HasBlockSwapLocalSections.heckePair
    (hs : HasBlockSwapLocalSections F r t v ψ a q)
    (hsp : IsSplitComponentEquivariant ((fam).p I) ((fam).l I) ψ)
    (Λ₀ : Eigenvalues N)
    (x : Langlands.fixedVectors (Langlands.smoothPart σ) (sphericalSubgroup k m))
    (hx : ∀ j : Fin (m + 2), smoothSphericalHeckeAction σ (standardHeckeElement k m j) x =
      standardHeckeScalar k Λ₀ j • x) :
    HasBlockSwapHeckePair F r t ψ (canonicalNormOnePullback hGL x.val.val) a q k Λ₀ :=
  hasBlockSwapHeckePair_of_localHeckeScalar F r t v ψ hsp a q
    (hs.localHeckeScalar F r t v) Λ₀ x hx

end Langlands.Global.GeneralLinearResidual
