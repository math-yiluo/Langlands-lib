import Langlands.Stabilization.Local.Weighted.Expansions.AuxiliaryFibre
import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactor

/-! # Restriction of the transfer factor to matching pairs in a fibre -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open scoped _root_.CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X H : SourceSpace F} {Y Z : StableSpace F}
  (A : CompactInclusion X H) (B : AuxiliaryFibre Y Z)
  (m : LocalMatching X Y) (n : LocalMatching H Z)

/-- The ambient matching pair consists of the two image points. -/
def FibrePair (x : m.N.Pairs Y.E) (y : n.N.Pairs Z.E) : Prop :=
  B.point x.val.1 = y.val.1 ∧ A.j x.val.2 = y.val.2

/-- Absolute normalizations agree at one pair if a pair exists. -/
def FibreAnchor : Prop :=
  (∃ x y, FibrePair A B m n x y) → ∃ x y, FibrePair A B m n x y ∧ m.A.Δ x = n.A.Δ y

/-- Root terms and the two complexes of the cohomological factor on the fibre. -/
structure FibreFactors : Prop where
  roots : ∀ x y, FibrePair A B m n x y →
    Bifactor.RootRestriction (m.A.relative.roots x) (n.A.relative.roots y)
  cycles : ∀ x y, FibrePair A B m n x y → ∀ x' y', FibrePair A B m n x' y' →
    Bifactor.PairingRestriction (m.A.relative.cycles x x') (n.A.relative.cycles y y')

set_option maxHeartbeats 1800000 in
/-- For any initial normalization, construct the restricted factor with its
covariance law and give the corresponding rescaling of the transfer map. -/
def FibreFactorsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X H : SourceSpace F} {Y Z : StableSpace F}
    {A : CompactInclusion X H} {B : AuxiliaryFibre Y Z}
    {m : LocalMatching X Y} {n : LocalMatching H Z}, FibreFactors A B m n →
    ∃ (c : ℂˣ) (a : Factors m.N X.D Y.S),
      a.relative = m.A.relative ∧ (∀ x, a.Δ x = c * m.A.Δ x) ∧
      (∀ x y, FibrePair A B m n x y → a.Δ x = n.A.Δ y) ∧
      (FibreAnchor A B m n → c = 1) ∧
      ∀ T, m.rows.IsTransfer T → (a.rows X.d Y.s m.reps).IsTransfer ((c : ℂ) • T)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.FibreFactorsStatement
