import Langlands.Global.AdelicAutomorphicLeviRestriction
import Langlands.Global.AdelicLeviSliceOrthogonality
import Langlands.Global.AdelicTopEisensteinContinuation

/-! # Normalized square-integrable tests on actual Levi quotients -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Set
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
open InducedInnerProductIntegrable (parameterPower_mul parameterPower_add parameterPower_zero
  parameterPower_map_of_mem_normOne)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "GA" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "P" => fam.P J
local notation "MA" => AdelicGroupPoints F M
local notation "iM" => fam.l J ≫ fam.p J
local notation "ι" => map F M G iM
local notation "lA" => map F M P (fam.l J)
local notation "δ" => halfModulusParameter F P

/-- Delorme's normalized Levi restriction at a fixed right translate. -/
def normalizedLeviFibre (φ : GA → ℂ) (k : GA) (m : MA) : ℂ :=
  fam.leviFibre J φ k m * parameterPower F P (-δ) (lA m)

theorem normalizedLeviFibre_of_normOne (φ : GA → ℂ) (k : GA) (m : normOneSubgroup F M) :
    fam.normalizedLeviFibre J φ k m.val = fam.leviFibre J φ k m.val := by
  rw [normalizedLeviFibre, parameterPower_map_of_mem_normOne _ (fam.l J) m.property, mul_one]

theorem normOneRationalRestriction_normalizedLeviFibre (φ : GA → ℂ) (k : GA) :
    normOneRationalRestriction (fam.normalizedLeviFibre J φ k) =
      normOneRationalRestriction (fam.leviFibre J φ k) :=
  funext fun q => fam.normalizedLeviFibre_of_normOne J φ k (Quotient.out q)

/-- The normalization removes the half-modulus action of the split centre. -/
theorem normalizedLeviFibre_splitCentreInvariant {φ : GA → ℂ}
    (hφ : IsSplitComponentEquivariant (fam.p J) (fam.l J) φ) (k : GA) :
    IsLeftInvariantUnder F M (RestrictionSplitCentre.canonicalSubgroup F M)
      (fam.normalizedLeviFibre J φ k) := by
  intro a ha m
  have hc := hφ a ha (ι m * k)
  have hna : parameterPower F P δ (lA a) * parameterPower F P (-δ) (lA a) = 1 := by
    rw [← parameterPower_add, add_neg_cancel, parameterPower_zero]
  unfold normalizedLeviFibre leviFibre
  rw [map_mul (ι) a m, mul_assoc, map_comp_apply_of_hom (fam.l J) a, hc,
    map_mul (lA) a m, parameterPower_mul]
  calc
    _ = (parameterPower F P δ (lA a) * parameterPower F P (-δ) (lA a)) *
        (φ (ι m * k) * parameterPower F P (-δ) (lA m)) := by ring
    _ = _ := by rw [hna, one_mul]

variable {K : Subgroup (AdelicGroupPoints F G)} (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))
  {N d e : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsG : SmoothOfRelativeDimension d G.X.hom)
  (hsM : SmoothOfRelativeDimension e (fam.M J).X.hom)
  (hcG : AdelicDifferentialCommutator F G hsG)
  (hcM : AdelicDifferentialCommutator F (fam.M J) hsM)

local notation "KM" => K.comap (ι).toMonoidHom
local notation "KM∞" => (KM).comap (ofInfinite F M).toMonoidHom
local notation "dK" => compactHaarProbability F G K hKc
local notation "dM" => normOneRationalQuotientHaarMeasure F M
local notation "ρM" => iM ≫ rho
local notation "A₂" => IsSquareIntegrableInducedForm K hKc rho hsG hcG (fam.p J) (fam.iU J) (fam.l J)

attribute [local instance] isClosedImmersion_p

/-- For a positive-size closed matrix embedding and the supplied ambient and Levi differential
data, assume `K` and its Levi pullback are maximal compact. Every normalized restriction of a
square-integrable inducing form is split-centre invariant and automorphic for the archimedean
subgroup of the Levi pullback and the restricted embedding. Its norm-one restriction is
square-integrable for compact Haar-almost every right translate. -/
def NormalizedLeviTestStatement : Prop :=
  0 < N → IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
    IsMaximalCompactSubgroup F M KM →
  ∀ φ : GA → ℂ, A₂ φ →
    (∀ k : K,
      IsAutomorphicFunctionOn F M hsM hcM (rationalSubgroup F M) KM∞ ρM
        (fam.normalizedLeviFibre J φ k.val) ∧
      IsLeftInvariantUnder F M (RestrictionSplitCentre.canonicalSubgroup F M)
        (fam.normalizedLeviFibre J φ k.val)) ∧
    (∀ᵐ k : K ∂dK, MemLp (normOneRationalRestriction (fam.normalizedLeviFibre J φ k.val)) 2 dM)

set_option maxHeartbeats 1200000 in
theorem normalizedLeviTest : fam.NormalizedLeviTestStatement J hKc rho hsG hsM hcG hcM := by
  intro hN hρ hK hMax φ hφ
  let : IsClosedImmersion (𝟙 M : M ⟶ M).hom.hom.left := by
    change IsClosedImmersion (𝟙 (fam.M J).X.left)
    infer_instance
  let hId : IsIwasawaCompact (𝟙 M) KM := by
    refine ⟨hMax.1, Set.eq_univ_of_forall fun m => ?_⟩
    exact ⟨m, ⟨m, by simp⟩, 1, (KM).one_mem, mul_one m⟩
  have hρM : IsClosedSubgroup ρM :=
    (((fam.isCompatible J).levi.isClosedSubgroup.comp
      (fam.isCompatible J).parabolic.isClosedSubgroup).comp hρ)
  let lam := parameterRestrict (fam.l J) (-δ)
  have htw (k : K) : hId.parameterTwist (fam.leviFibre J φ k.val) lam =
      fam.normalizedLeviFibre J φ k.val := by
    funext m
    have hH : hId.height m = characterLog F M m := by simpa using hId.height_map m
    change fam.leviFibre J φ k.val m * hId.heightPower lam m =
      fam.leviFibre J φ k.val m * parameterPower F P (-δ) (lA m)
    rw [IsIwasawaCompact.heightPower, hH]
    change fam.leviFibre J φ k.val m * parameterPower F M (parameterRestrict (fam.l J) (-δ)) m =
      fam.leviFibre J φ k.val m * parameterPower F P (-δ) (lA m)
    rw [parameterPower_pullback]
  refine ⟨fun k => ⟨?_, fam.normalizedLeviFibre_splitCentreInvariant J hφ.2.1 k.val⟩, ?_⟩
  · rw [← htw k]
    exact hId.isAutomorphicFunctionOn_parameterTwist_of_isIso hsM hcM hMax ρM hρM
      (fam.automorphicLeviRestriction J rho hsG hsM hcG hcM hN hK φ hφ.1 k) lam
  · filter_upwards [fam.ae_memLp_normOneLeviRestriction J hKc rho hsG hcG hφ] with k hk
    rw [fam.normOneRationalRestriction_normalizedLeviFibre J]
    exact hk

end Langlands.Global.StandardParabolicFamily
