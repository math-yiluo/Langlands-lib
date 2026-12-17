import Langlands.Endoscopy.GLNormalization
import Langlands.Endoscopy.Parameter.LocalWeilDeligne
import Langlands.Endoscopy.Parameter.LClassOperations

/-! # The two local GL normalizations on L-classes -/

noncomputable section
namespace Langlands.Endoscopy.GLNormalization
open Parameter Parameter.LocalKind Correspondence Weil.Local WeilDeligneRepresentation
open LocalFactor LocalFactor.CommonClosure
universe uF uP uA
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology

/-- Local GL parameters at positive rank, up to simultaneous conjugacy. -/
abbrev LocalLClass (n : ℕ+) := LClass nonarchimedean (localWeilGroup F) n

/-- The geometric pair, with the parameter conditions and rank forgotten. -/
def geometricPair {n : ℕ+} (X : LocalLClass F n) : LocalPairClass.{uF,uP} F :=
  parameterForget F (localWDClass F n X)

/-- The Artin factors on L-classes are the geometric factors on the ordinary
contragredients, also expressed using the tensor product on L-classes. -/
def FactorsOnDuals : Prop :=
  ∀ (m n : ℕ+) (X : LocalLClass F m) (Y : LocalLClass F n),
    let D := geometricPair.{uF,uP} F X
    let E := geometricPair.{uF,uP} F Y
    let D' := geometricPair.{uF,uP} F (n := m) (dualLClass X)
    let E' := geometricPair.{uF,uP} F (n := n) (dualLClass Y)
    artinPairL F D E = arithmeticPairLFactor F D' E' ∧
    artinPairL F D E = WeilDeligne.rationalLFactorClass (localInertia F)
      (localGeometricFrobenius F) (geometricPair.{uF,uP} F (n := m*n)
        (tensorLClass (dualLClass X) (dualLClass Y))) ∧
    ∀ (eC : ReciprocityFamily F) (ε : NonabelianSystem.Assignment.{uF,uP} F)
      (hε : NonabelianSystem.IsSystem F eC ε) (ψ : NontrivialAdditiveCharacter F) (z : ℂˣ × ℤ),
      IsArtinPairEpsilon F eC ε hε ψ D E z ↔ IsArithmeticPairEpsilonFactor F eC ε hε ψ D' E' z.1 z.2

/-- Pull back a family in the direction from parameters to representations. -/
def onLClasses (c : FullMap.{uF,uP,uA} F) (n : ℕ+) (X : LocalLClass F n) :
    AutomorphicClass.{uF,uA} F n := c n (localWDClass F n X)

/-- Inverse in the direction from representations to L-classes. -/
def recL (c : FullMap.{uF,uP,uA} F) (h : ∀ n, Function.Bijective (onLClasses F c n)) (n : ℕ+) :
    AutomorphicClass.{uF,uA} F n ≃ LocalLClass F n :=
  (Equiv.ofBijective _ (h n)).symm

/-- The four single-input compatibility conditions on the indicated normalization. -/
def OperationsOnL (e : ReciprocityCandidate F) (c : FullMap.{uF,uP,uA} F) : Prop :=
  (∀ χ : QuasiCharacter F, IsRankOneCharacter F χ
    (onLClasses F c 1 (characterLClass (RankOne.weilCharacter F e χ)))) ∧
  (∀ n X (χ : QuasiCharacter F), IsCharacterTwist F χ (onLClasses F c n X)
    (onLClasses F c n (twistLClass (RankOne.weilCharacter F e χ) X))) ∧
  (∀ n X w, CentralActsBy F (onLClasses F c n X) (reciprocityHom F e w)
    (determinantLClass X w)) ∧
  ∀ n X, IsSmoothDual F (onLClasses F c n X) (onLClasses F c n (dualLClass X))

/-- Both normalizations use a single geometric system. Each geometric and Artin
predicate includes existence of a self-dual measure and quantifies over every such measure. -/
def FactorsOnL (e : ReciprocityCandidate F) (c : FullMap.{uF,uP,uA} F) : Prop :=
  ∃ (eC : ReciprocityFamily F) (ε : NonabelianSystem.Assignment.{uF,uP} F)
    (hε : NonabelianSystem.IsSystem F eC ε), IsBaseReciprocity F e eC ∧
    ∀ (ψ : NontrivialAdditiveCharacter F) (r t : ℕ)
      (X : LocalLClass F r.succPNat) (Y : LocalLClass F t.succPNat),
      let D := localWDClass.{uF,uP} F r.succPNat X
      let E := localWDClass.{uF,uP} F t.succPNat Y
      IsPairLCompatibleAt F ψ D E (onLClasses F c _ X) (onLClasses F c _ Y) ∧
      IsPairEpsilonCompatibleAt F eC ε hε ψ D E (onLClasses F c _ X) (onLClasses F c _ Y) ∧
      ArtinFactorsAt F eC ε hε ψ D E (onLClasses F (artinMap F c) _ X)
        (onLClasses F (artinMap F c) _ Y)

/-- Comparison of the transported families and their inverses, including the
rank-one reciprocity square, the operations, and local factors. -/
def ComparisonOnL (c : FullMap.{uF,uP,uA} F) : Prop :=
  ∃ (hd : ∀ n, Function.Bijective (onLClasses F c n))
    (ha : ∀ n, Function.Bijective (onLClasses F (artinMap F c) n))
    (e : ReciprocityCandidate F), IsGeometricReciprocity F e ∧ ReciprocitySquare F e c ∧
    OperationsOnL F e c ∧ OperationsOnL F (artinReciprocity F e) (artinMap F c) ∧
    FactorsOnL F e c ∧
    (∀ n X, onLClasses F (artinMap F c) n X = onLClasses F c n (dualLClass X) ∧
      IsSmoothDual F (onLClasses F c n X) (onLClasses F (artinMap F c) n X)) ∧
    ∀ n (π : AutomorphicClass.{uF,uA} F n),
      recL F (artinMap F c) ha n π = dualLClass (recL F c hd n π) ∧
      ∀ τ, IsSmoothDual F π τ → recL F (artinMap F c) ha n π = recL F c hd n τ

/-- The factor identities are independent of any correspondence. The rest
applies to every family satisfying the native full correspondence specification. -/
def LClassNormalizationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p), FactorsOnDuals.{uF,uP} F ∧
    ∀ c : FullMap.{uF,uP,uA} F, IsFullCorrespondence F c → ComparisonOnL F c

end Langlands.Endoscopy.GLNormalization
