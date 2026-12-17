import Langlands.Correspondence.FullSpecification
import Langlands.Correspondence.AssemblyDual
import Langlands.Correspondence.ZeroMonodromyExtension
import Langlands.WeilDeligne.TensorDual

/-! # Artin and Deligne conventions on the full local GL correspondence -/

noncomputable section

namespace Langlands.Endoscopy.GLNormalization

open Langlands.Correspondence Langlands.Weil.Local Langlands.WeilDeligneRepresentation
open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Polynomial

universe uF uP uA

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance normalizationTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

local instance normalizationRing : IsTopologicalRing F.Carrier := by
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  infer_instance

/-- In the Weil-to-units direction the change composes with inversion on units. -/
def artinReciprocity (e : ReciprocityCandidate F) : ReciprocityCandidate F :=
  e.trans { toMulEquiv := MulEquiv.inv F.Carrierˣ
            continuous_toFun := continuous_inv
            continuous_invFun := continuous_inv }

/-- Duality of actual Frobenius-semisimple classes, including the monodromy. -/
def parameterDual {n : ℕ+} (D : WeilDeligneClass.{uF,uP} F n) :
    WeilDeligneClass.{uF,uP} F n :=
  Classical.choose (AssemblyDual.exists_isDualOf F D)

theorem parameterForget_dual {n : ℕ+} (D : WeilDeligneClass.{uF,uP} F n) :
    parameterForget F (parameterDual F D) = dualClass (parameterForget F D) :=
  Classical.choose_spec (AssemblyDual.exists_isDualOf F D)

/-- The Artin family in the direction from parameter to representation. -/
def artinMap (c : FullMap.{uF,uP,uA} F) : FullMap.{uF,uP,uA} F :=
  fun n D => c n (parameterDual F D)

/-- The direction of AGIKMS F.4 for either convention. -/
def recGL (c : FullMap.{uF,uP,uA} F) (hc : RankwiseBijective F c) (n : ℕ+) :
    AutomorphicClass.{uF,uA} F n ≃ WeilDeligneClass.{uF,uP} F n :=
  (Equiv.ofBijective (c n) (hc n)).symm

/-- Geometric Euler determinant of the dual of the entire tensor pair. -/
def artinPairL (X Y : LocalPairClass.{uF,uP} F) : RatFunc ℂ :=
  WeilDeligne.rationalLFactorClass (localInertia F) (localGeometricFrobenius F)
    (dualClass (tensorClass X Y))

/-- Artin epsilon via the two dual pairs, keeping the system, character and
self-dual measure conventions of the geometric predicate. -/
def IsArtinPairEpsilon (eC : ReciprocityFamily F)
    (ε : NonabelianSystem.Assignment.{uF,uP} F) (hε : NonabelianSystem.IsSystem F eC ε)
    (ψ : NontrivialAdditiveCharacter F) (X Y : LocalPairClass.{uF,uP} F) (z : ℂˣ × ℤ) : Prop :=
  IsArithmeticPairEpsilonFactor F eC ε hε ψ (dualClass X) (dualClass Y) z.1 z.2

/-- Clause (2) for one pair and one additive character. Both JPSS factors use
that same character and each of its self-dual measures. -/
def ArtinFactorsAt (eC : ReciprocityFamily F)
    (ε : NonabelianSystem.Assignment.{uF,uP} F) (hε : NonabelianSystem.IsSystem F eC ε)
    (ψ : NontrivialAdditiveCharacter F) {r t : ℕ}
    (D : WeilDeligneClass.{uF,uP} F r.succPNat) (E : WeilDeligneClass.{uF,uP} F t.succPNat)
    (π : AutomorphicClass.{uF,uA} F r.succPNat) (τ : AutomorphicClass.{uF,uA} F t.succPNat) : Prop :=
  (∃ μ : LocalAdditiveHaarMeasure F, IsSelfDualMeasure F ψ μ) ∧
    ∀ μ : LocalAdditiveHaarMeasure F, IsSelfDualMeasure F ψ μ →
      ∃ (P : ℂ[X]) (z : ℂˣ × ℤ),
        IsAutomorphicPairLPolynomial F ψ μ π τ P ∧
        artinPairL F (parameterForget F D) (parameterForget F E) =
          (algebraMap ℂ[X] (RatFunc ℂ) P)⁻¹ ∧
        IsAutomorphicPairEpsilonFactor F ψ μ π τ z ∧
        IsArtinPairEpsilon F eC ε hε ψ (parameterForget F D) (parameterForget F E) z

/-- One geometric system over `e` computes all the Artin factors by duality. -/
def ArtinFactorCompatibility (e : ReciprocityCandidate F) (a : FullMap.{uF,uP,uA} F) : Prop :=
  ∃ (eC : ReciprocityFamily F) (ε : NonabelianSystem.Assignment.{uF,uP} F)
    (hε : NonabelianSystem.IsSystem F eC ε), IsBaseReciprocity F e eC ∧
    ∀ (ψ : NontrivialAdditiveCharacter F) (r t : ℕ)
      (D : WeilDeligneClass.{uF,uP} F r.succPNat) (E : WeilDeligneClass.{uF,uP} F t.succPNat),
      ArtinFactorsAt F eC ε hε ψ D E (a _ D) (a _ E)

/-- The five conditions in Artin normalization on the native class spaces. -/
def IsArtinCorrespondence (a : FullMap.{uF,uP,uA} F) : Prop :=
  RankwiseBijective F a ∧ DualCompatibility F a ∧
    ∃ e : ReciprocityCandidate F, IsGeometricReciprocity F e ∧
      RankOneCompatibility F (artinReciprocity F e) a ∧
      ArtinFactorCompatibility F e a ∧
      TwistCompatibility F (artinReciprocity F e) a ∧
      DeterminantCompatibility F (artinReciprocity F e) a

/-- The rank-one square, with arithmetic Frobenius mapping to a uniformizer. -/
def ReciprocitySquare (e : ReciprocityCandidate F) (c : FullMap.{uF,uP,uA} F) : Prop :=
  (∀ x : F.Carrierˣ, (artinReciprocity F e).symm x = e.symm x⁻¹) ∧
  F.canonicalTopologicalData.orderHom (reciprocityHom F (artinReciprocity F e)
    (localGeometricFrobenius F)⁻¹) = Multiplicative.ofAdd (1 : ℤ) ∧
  ∀ χ : QuasiCharacter F,
    weilCharacter F (artinReciprocity F e) χ = (weilCharacter F e χ)⁻¹ ∧
    ∃ D : WeilDeligneClass.{uF,uP} F 1,
      IsRankOneParameterCharacter F (weilCharacter F e χ) D ∧
      IsRankOneParameterCharacter F (weilCharacter F (artinReciprocity F e) χ) (parameterDual F D) ∧
      IsRankOneCharacter F χ (c 1 D) ∧ artinMap F c 1 (parameterDual F D) = c 1 D

/-- The two inverse families agree after duality on either side. -/
def Comparison (c : FullMap.{uF,uP,uA} F) (hc : IsFullCorrespondence F c) : Prop :=
  ∃ ha : IsArtinCorrespondence F (artinMap F c),
    (∃ e : ReciprocityCandidate F, IsGeometricReciprocity F e ∧ ReciprocitySquare F e c) ∧
    (∀ n D, IsSmoothDual F (c n D) (artinMap F c n D)) ∧
    ∀ n (π : AutomorphicClass.{uF,uA} F n),
      recGL F (artinMap F c) ha.1 n π = parameterDual F (recGL F c hc.1 n π) ∧
      ∀ τ, IsSmoothDual F π τ → recGL F (artinMap F c) ha.1 n π = recGL F c hc.1 n τ

/-- AGIKMS Appendix F.4 in Weil–Deligne pair coordinates. -/
def NormalizationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (c : FullMap.{uF,uP,uA} F)
    (hc : IsFullCorrespondence F c), Comparison F c hc

end Langlands.Endoscopy.GLNormalization
