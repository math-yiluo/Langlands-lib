import Langlands.Stabilization.Geometric.CoefficientTransport
import Langlands.Stabilization.Geometric.OrdinaryLeviWeights
import Langlands.Stabilization.Geometric.OrdinaryLevelInduction

/-! # Stable summands on the two descriptions of an ordinary Levi pair -/

noncomputable section

open Langlands.Global Function
open scoped Classical

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F]

namespace LeviExtensionSum

open Coefficient

variable {E : Type} (D : LeviExtensionSum.{0,0,0,0} E)

/-- The orbits and the actual matrix data used for their three global
weights. No common value of a stable sum on a class is specified. -/
structure OrdinaryOrbits (F : Type) [Field F] [NumberField F] (ι : E → ℂ) where
  P : Type
  X : P → LeviPairOrbit.{0}
  globalData : ∀ p, OrdinaryLeviWeights.{0,0} F (X p)
  left : D.Left → P
  right : D.Right → P
  leftLabels : OrbitLabels left (fun p => (X p).Left)
  rightLabels : OrbitLabels right (fun p => (X p).Right)
  primeWeyl : ∀ x, D.primeRatio x.1 x.2 = (X (left x)).prime.ratio
  starWeyl : ∀ x, D.ratio x.1 = (X (right x)).ambient.ratio
  group : ∀ x, ι x.1 = (arthurCoefficient (globalData (left x)).A : ℂ)
  levi : ∀ y, D.weight y.1 y.2.1 = (arthurCoefficient (globalData (right y)).B : ℂ)
  extension : ∀ y, D.extensionWeight y.1 y.2.1 y.2.2 =
    (iLevi (globalData (right y)).D (globalData (right y)).E : ℂ)

variable {D} {ι : E → ℂ} (O : D.OrdinaryOrbits F ι)
    (S T : CoefficientSystem.{0,0,0,0} F)

/-- Stable basis labels on the Levi of the auxiliary group and on its
realization as an endoscopic group of a Levi. The local values transform
with the normalization of the extended basis. -/
structure OrdinaryOrbits.Rows (R : S.Comparisons T) where
  src : D.Left → ↥S.settings
  tgt : D.Right → ↥T.settings
  quasi : ∀ x, (src x).val.G.toMultipleGroup.IsQuasiSplit
  domain : ∀ x, Set (src x).val.D.ΔE
  stable : ∀ x, domain x ⊆ (src x).val.D.Δ
  value : ∀ x, ↥(domain x) → ℂ
  label : ∀ y : D.Right, D.Index y.1 y.2.1 → (tgt y).val.D.ΔE
  targetStable : ∀ y i, label y i ∈ (tgt y).val.D.Δ
  matchRow : ∀ x y, O.left x = O.right y →
    ∃ X, R (src x) (tgt y) X ∧ ∃ m : ↥(domain x) ↪ D.Index y.1 y.2.1,
      (∀ d, label y (m d) = Equiv.sigmaCongr X.part X.index d.val ∧
        D.value y.1 y.2.1 y.2.2 (m d) = (X.scale d.val : ℂ) * value x d) ∧
      ∀ i, i ∉ Set.range m → D.coeff y.1 y.2.1 i = 0 ∨ D.value y.1 y.2.1 y.2.2 i = 0

variable {O S T} {R : S.Comparisons T} (H : O.Rows S T R)
    (k : GeometricRange) (b : ∀ i, S.Lower i) (c : ∀ j, T.Lower j)

def OrdinaryOrbits.Rows.term (x : D.Left) (d : ↥(H.domain x)) : ℂ :=
  (S.families (H.src x) (b (H.src x))).residualCoordinates k d.val.1 d.val.2 * H.value x d

/-- The prescribed stable coefficient of each extension label. -/
def OrdinaryOrbits.Rows.Coefficients : Prop :=
  ∀ y i, D.coeff y.1 y.2.1 i =
    (T.families (H.tgt y) (c (H.tgt y))).residualCoordinates k (H.label y i).1 (H.label y i).2

end LeviExtensionSum

/-- Passage from the individual stable terms and ordinary global weights
to the complete orbit data used in the rearrangement of (10.6) and (10.12). -/
def OrdinaryPairClassesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F],
  (∀ {A : CoefficientCase.{0,0,0,0} F} {L : OrbitalLevis A}
    (X : GeometricLeviExpansion.{0,0,0,0,0} L) (h : A.G.toMultipleGroup.IsQuasiSplit)
    (f : A.T.space) (j : L.Index), X.StableLocal →
    (∀ t, ((X.inner j).levi t).RestrictionLaws) →
    (X.inner j).Δ ⊆ (L.levi j).M.D.Δ ∧
    (X.rows f j).evaluate (X.stableValue f j) =
      ∑ᶠ d : ↥(X.inner j).Δ, (L.levi j).M.C.b (X.quasiSplit h j) d.val *
        X.S j (.inr ⟨X.quasiSplit h j⟩) d f) ∧
  (∀ [DecidableEq (Place F)] {A : CoefficientCase.{0,0,0,0} F} {L : OrbitalLevis A}
    {V : Finset (Place F)} (X : L.Level V) (t : ∀ j, (L.levi j).M.T.space)
    (q : ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit)
    (sM : ∀ j, (X.sub j).I.Stable → ℂ), X.StableInputs t sM → ∀ j,
    (support fun d : ↥(X.sub j).D.Δ => (X.sub j).C.bEll (q j) d.val *
      (X.sub j).levelStableValue (t j) (sM j) d.val).Finite →
    X.stableSummand t q sM j =
      ∑ᶠ d : ↥(X.sub j).D.Δ, (X.sub j).C.bEll (q j) d.val *
        (X.sub j).levelStableValue (t j) (sM j) d.val) ∧
  ∀ {E : Type} (D : LeviExtensionSum.{0,0,0,0} E) (ι : E → ℂ) (O : D.OrdinaryOrbits F ι)
    (S T : CoefficientSystem.{0,0,0,0} F),
    S.Inputs → T.Inputs → (∀ i : ↥S.settings, i.val.D.NormalizedTests) →
    (∀ i, (S.transfers i).Matches) → (∀ j, (T.transfers j).Matches) →
    ∀ (R : S.Comparisons T), S.CompatibleChoices T R →
    ∀ (H : O.Rows S T R) (k : GeometricRange) b c, S.IsSolution b → T.IsSolution c →
    H.Coefficients k c → (∀ x, (support (H.term k b x)).Finite) →
    D.Supported ∧ Nonempty (D.PairClasses.{0,0,0,0,0} ι (fun e j => ∑ᶠ d, H.term k b ⟨e,j⟩ d))

end Langlands.Stabilization.Geometric
