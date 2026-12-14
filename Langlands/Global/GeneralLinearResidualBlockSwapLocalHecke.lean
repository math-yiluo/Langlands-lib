import Langlands.Automorphic.GeneralLinearCanonicalHeckeSamples
import Langlands.Global.GeneralLinearResidualBlockSwapHeckePairing
import Langlands.Global.AdelicSplitCentreUnitaryCharacter
import Langlands.Global.AdelicWeakRemainderCentralNorm
import Langlands.Global.AdelicWeylCentralPairing

/-! # Local Hecke integrals and the two-block packet pairing -/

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

/-- The ordinary local orbit is spherical and convolution against each
standard Hecke function has the scalar of the two twisted blocks. -/
def HasBlockSwapLocalHeckeScalar (ψ : A → ℂ)
    (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) (q : ℝ) : Prop :=
  ∀ j : Fin (m + 2), ∃ R : ℝ, ∀ z : ℂ, R < z.re → ∀ g : A,
    let b : L → ℂ := fun h => tw ψ z (g * (ins) h)
    (∀ (u : sphericalSubgroup k m) h, b (h * (u : L)) = b h) ∧
      (∫ h, standardHeckeElement k m j h * b h ∂sphericalHaar k m) =
        standardHeckeScalar k (twoBlockLineEigenvalues r t a q z) j * tw ψ z g

/-- The centred line contributes no character on the ambient positive centre. -/
theorem blockSwap_parameterTwist_central (ψ : A → ℂ)
    (hsp : IsSplitComponentEquivariant ((fam).p I) ((fam).l I) ψ)
    (z : ℂ) (c : canonicalSubgroup F G) (g : A) : tw ψ z (c.val * g) = tw ψ z g := by
  obtain ⟨y, hy⟩ := (fam).exists_centralPoint_eq c.property
  let p := (fam).splitLift (show I ≤ (fam).top from (I).property) y
  have hp : AdelicGroupPoints.map F ((fam).P I) G ((fam).p I) p.val ∈ canonicalSubgroup F G := by
    rw [show AdelicGroupPoints.map F ((fam).P I) G ((fam).p I) p.val = (fam).centralPoint y from
      (fam).map_splitLift (I).property y, hy]
    exact c.property
  have hv := GeneralLinearStandardFamily.relativeBlockParameter_mem F B (firstBlock r t)
  rw [relativeParameterSpace, Submodule.mem_iInf] at hv
  have hv₀ := hv p.val
  rw [Submodule.mem_iInf] at hv₀
  have hv' := hv₀ hp
  change realParameterPairing F ((fam).P I) (relativeBlockParameter F B (firstBlock r t))
    (characterLog F ((fam).P I) p.val) = 0 at hv'
  have he := congrFun ((fam).centralTranslate_parameterTwist I hI₀ hsp
    (z • blockSwapLineFamilyParameter F r t) y) g
  change tw ψ z (g * (fam).centralPoint y) =
    parameterPower F ((fam).P I) (z • blockSwapLineFamilyParameter F r t) p.val * tw ψ z g at he
  rw [← hy, ((fam).centralPoint_commute y g).eq, he, parameterPower,
    ← realToComplexParameter_relativeBlockParameter_firstBlock F r t, map_smul,
    LinearMap.smul_apply, complexParameterPairing_realToComplex, hv', Complex.ofReal_zero,
    smul_zero, Complex.exp_zero, one_mul]


private def projectedAdjointSum (n : ℕ) {Idx : Type} [Fintype Idx] (w : Idx → ℂ)
    (u : Idx → normOneSubgroup F (groupScheme (Fin n) 𝕜)) (c : ℂ)
    (y : Lp ℂ 2 (canonicalMeasure F (groupScheme (Fin n) 𝕜))) : Prop :=
  let h := isConnectedReductive_generalLinear F (Fin n)
  ∑ i, conj (w i) • normOneL2RightTranslate h (u i)⁻¹ (canonicalNormOnePullback h y) =
    conj c • canonicalNormOnePullback h y

/-- The fixed vector and the moving section may be sampled simultaneously
for a split-equivariant inducing section. -/
theorem hasBlockSwapHeckePair_of_localHeckeScalar (ψ : A → ℂ)
    (hsp : IsSplitComponentEquivariant ((fam).p I) ((fam).l I) ψ)
    (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) (q : ℝ)
    (hsec : HasBlockSwapLocalHeckeScalar F r t v ψ a q)
    (Λ₀ : Eigenvalues N)
    (x : Langlands.fixedVectors (Langlands.smoothPart σ) (sphericalSubgroup k m))
    (hx : ∀ j : Fin (m + 2), smoothSphericalHeckeAction σ (standardHeckeElement k m j) x =
      standardHeckeScalar k Λ₀ j • x) :
    HasBlockSwapHeckePair F r t ψ (canonicalNormOnePullback hGL x.val.val) a q k Λ₀ := by
  intro j
  have hxj := exists_canonicalHeckeSamples m v x j (standardHeckeScalar k Λ₀ j) (hx j)
  refine hxj.elim fun S hS => ?_
  refine ⟨Fin S.size, Finset.univ, S.coefficients, fun i => normOneLocalMatrix m v (S.points i), ?_, ?_⟩
  swap
  · let u := fun i => normOneLocalMatrix m v (S.points i)
    have he : projectedAdjointSum F (m + 1) S.coefficients u (standardHeckeScalar k Λ₀ j) x.val.val := hS.2
    have he' : projectedAdjointSum F N S.coefficients u (standardHeckeScalar k Λ₀ j) x.val.val := he
    exact he'
  obtain ⟨R, hR⟩ := hsec j
  refine ⟨R, fun z hz g => ?_⟩
  obtain ⟨hb, he⟩ := hR z hz g
  have hpt (h : L) : tw ψ z (g * (normOneLocalMatrix m v h).val) = tw ψ z (g * (ins) h) := by
    obtain ⟨c, hc⟩ := exists_canonicalSubgroup_mul_projection hGL ((ins) h)
    rw [hc, ← mul_assoc, (Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G c.property) g),
      mul_assoc, blockSwap_parameterTwist_central F r t ψ hsp]
    rfl
  unfold finiteRightTranslateSum
  simp only [hpt]
  have hsum := hS.1 (fun h => tw ψ z (g * (ins) h)) hb
  exact hsum.symm.trans he

end Langlands.Global.GeneralLinearResidual
