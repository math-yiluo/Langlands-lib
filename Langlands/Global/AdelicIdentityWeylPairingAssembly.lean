import Langlands.Global.AdelicWeylIdentityFourierEvaluation
import Langlands.Global.AdelicNormalizedPairingCorootPolynomial
import Langlands.Global.AdelicEisensteinImaginaryContinuation

/-! # Normalized Levi pairings for the retained Weyl labels -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (P : StandardIndex F G fam.i fam.ν)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Param" J:max => RealCharacterParameter F (fam.P J)
local notation "Roots" J:max => fam.relativeSimpleRoots J
local notation "Form" => (AdelicGroupPoints F G → ℂ)

attribute [local instance] isClosedImmersion_p

/-- An integrable unitary component paired with an untwisted inducing form has the
spatial polynomial of an identity Weyl term with weight one. -/
theorem exists_identityWeylPairingPolynomial {J : Idx} (hJ : J = P) (freq : Param J)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p P) K)
    {φ ψ : Form} (hφ : IsSplitComponentEquivariant (fam.p P) (fam.l P) φ)
    (hψ : fam.HasExponent P
      (imaginaryParameter F (fam.P P) (cast (congrArg (fun J => Param J) hJ) freq)) ψ)
    (hInt : ∀ x ∈ fam.positiveSplitComponent P,
      Integrable (fam.squareIntegrablePairingIntegrand K P x φ ψ)
        (fam.squareIntegrablePairingMeasure K hK.isCompact P)) :
    ∃ p : MvPolynomial (Roots J) ℂ,
      ∀ (x : fam.positiveSplitComponent P) (c : Roots P → ℝ),
        characterLog F (fam.P P) x.val = ∑ α, c α • fam.relativeCoroot P α →
        Integrable (fam.squareIntegrablePairingIntegrand K P x.val φ ψ)
          (fam.squareIntegrablePairingMeasure K hK.isCompact P) ∧
        fam.normalizedPairing K hK.isCompact P x.val φ ψ =
          fam.identityWeylSpatialTerm P hJ freq p 1 c := by
  subst J
  change fam.HasExponent P (imaginaryParameter F (fam.P P) freq) ψ at hψ
  obtain ⟨p, hp⟩ := fam.normalizedPairingCorootPolynomial P hK hφ hψ
    (parameterRealPart_imaginaryParameter freq) hInt
  refine ⟨p, fun x c hlog => ⟨hInt _ x.property, ?_⟩⟩
  have hTwist : hK.parameterTwist φ 0 = φ := by
    funext g
    simp [IsIwasawaCompact.parameterTwist, IsIwasawaCompact.heightPower]
  simpa only [hTwist, zero_sub, identityWeylSpatialTerm, reindexCorootCoordinates_rfl, one_mul]
    using (hp 0 x).2 c hlog

variable {Label : Type*} [Fintype Label]
  (Q : Label → StandardIndex F G fam.i fam.ν) (a : Label → normalizerPoints fam.i)
  (freq : ∀ l : Label, RealCharacterParameter F (fam.P (Q l)))
  (p : ∀ l : Label, MvPolynomial (fam.relativeSimpleRoots (Q l)) ℂ) (weight : Label → ℂ)

local notation "Retained" => {l : Label // Q l = P ∧ (QuotientGroup.mk (a l) : relativeWeylGroup fam.i) = 1}

/-- When the retained Weyl labels enumerate the unitary components of the tested form,
the sum of the matching untwisted polynomials is the normalized pairing multiplied by
the common weight. Absolute convergence follows from the component integrals. -/
def IdentityWeylNormalizedPairingStatement : Prop :=
  ∀ (K : Subgroup (AdelicGroupPoints F G)) (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))
    (φ ψ : Form) (component : Retained → Form) (κ : ℂ),
    ψ = ∑ l : Retained, component l →
    (∀ l : Retained, weight l.val = κ) →
    (∀ (l : Retained) (x : fam.positiveSplitComponent P) (c : Roots P → ℝ),
      characterLog F (fam.P P) x.val = ∑ α, c α • fam.relativeCoroot P α →
      Integrable (fam.squareIntegrablePairingIntegrand K P x.val φ (component l))
        (fam.squareIntegrablePairingMeasure K hKc P) ∧
      fam.normalizedPairing K hKc P x.val φ (component l) =
        fam.identityWeylSpatialTerm P l.property.1 (freq l.val) (p l.val) 1 c) →
    ∀ (x : fam.positiveSplitComponent P) (c : Roots P → ℝ),
      characterLog F (fam.P P) x.val = ∑ α, c α • fam.relativeCoroot P α →
      Integrable (fam.squareIntegrablePairingIntegrand K P x.val φ ψ)
        (fam.squareIntegrablePairingMeasure K hKc P) ∧
      fam.identityWeylSpatialSum P Q a freq p weight c =
        κ * fam.normalizedPairing K hKc P x.val φ ψ

theorem identityWeylNormalizedPairing :
    fam.IdentityWeylNormalizedPairingStatement P Q a freq p weight := by
  classical
  intro K hKc φ ψ component κ hSplit hWeight hComponent x c hlog
  have hIntegrand : fam.squareIntegrablePairingIntegrand K P x.val φ ψ = fun z =>
      ∑ l : Retained, fam.squareIntegrablePairingIntegrand K P x.val φ (component l) z := by
    rw [hSplit]
    funext z
    simp only [squareIntegrablePairingIntegrand, Finset.sum_apply, map_sum, Finset.mul_sum]
  have hInt (l : Retained) (_ : l ∈ Finset.univ) :
      Integrable (fam.squareIntegrablePairingIntegrand K P x.val φ (component l))
        (fam.squareIntegrablePairingMeasure K hKc P) := (hComponent l x c hlog).1
  refine ⟨hIntegrand ▸ integrable_finsetSum Finset.univ hInt, ?_⟩
  have hPair : fam.normalizedPairing K hKc P x.val φ ψ =
      ∑ l : Retained, fam.normalizedPairing K hKc P x.val φ (component l) := by
    unfold normalizedPairing
    rw [hIntegrand, integral_finsetSum Finset.univ hInt, Finset.mul_sum]
  rw [hPair, Finset.mul_sum]
  unfold identityWeylSpatialSum
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hWeight l, (hComponent l x c hlog).2]
  simp only [identityWeylSpatialTerm, one_mul]

end Langlands.Global.StandardParabolicFamily
