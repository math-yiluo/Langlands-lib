import Langlands.Covering.KazhdanPatterson.KPCoveredLeviStarDetectionStatement
import Langlands.AllFieldBZ.Representation.Jacquet.Parabolic
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts

/-! # Character comparison on regular block powers for normalized Jacquet modules -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open JacquetLanglands (IsRegularSemisimple HasCharacterValue)

attribute [local instance] trivialCoefficientAction

section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

open Classical in
/-- The local distribution character value where defined, extended by zero. -/
noncomputable def kpLinearCharacter (τ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear r F))
    (t : GeneralLinear r F) : ℂ :=
  haveI := LocalFieldTopology.generalLinear_t2Space F r
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  if h : ∃ a : ℂ, ∃ hτ : IsAdmissible τ.representation, HasCharacterValue τ.representation hτ t a
  then h.choose else 0

/-- The root sum in (3.2) divided by the Weyl factor at the power, with the
rank-dependent lift constant left outside the sum. -/
noncomputable def kpLinearRootTrace (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (τ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear r F)) (x : GeneralLinear r F) : ℂ :=
  (kpWeylDiscriminantFactor (x ^ n) : ℂ)⁻¹ *
    ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
      (kpWeylDiscriminantFactor t : ℂ) * kpLinearCharacter τ t *
        (ε.val (kpTwistedStarLiftRatio hn K H c x t) : ℂ)

end

/-- The full-group lifting relation descends to an identity of character values
on block stars when the linear Jacquet module is zero or an external tensor. -/
def KPJacquetStarFormulaStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
      LocalFieldData.ofInstances F
    ∀ (r : ℕ) (B : BlockShape r), 0 < B.length →
    letI := (D r).topology
    ∀ (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear r F))
      (L : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε),
      IsKPCharacterLift hn (K r) H c (D r) ε L.obj.representation π.representation →
      letI := T.topology
      let J := (T.normalizedJacquetFunctor B).obj π
      let Jt := (kpNormalizedJacquet (G r) (D r) hn ε B).obj L
      ∀ x : B.Levi F, (∀ i, IsRegularSemisimple (x i ^ n)) →
      (Subsingleton J → HasKPLeviStarValue hn K H c (D r) ε B Jt x 0) ∧
      ∀ τ : ∀ i, SmoothRep.{0, 0, 0} ℂ (GeneralLinear (B.size i) F),
        Nonempty (J.representation.Equiv (FiniteTensor.externalSmoothObject τ).representation) →
        (∀ i, (τ i).representation.IsIrreducible) →
        HasKPLeviStarValue hn K H c (D r) ε B Jt x
          ((kpCharacterLiftConstant F r n c : ℂ)⁻¹ *
            ∏ i, kpLinearRootTrace hn (K (B.size i)) H c ε (τ i) (x i))

end Langlands.KazhdanPatterson
