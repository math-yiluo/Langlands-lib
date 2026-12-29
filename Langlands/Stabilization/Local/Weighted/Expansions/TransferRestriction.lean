import Langlands.Stabilization.Local.Weighted.Expansions.CentralizerRestriction

/-! # Restriction and geometric transfer in the inner case -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X H : SourceSpace F} {Y Z : StableSpace F}

/-- Comparison of correspondence loci and absolute transfer factors on an
auxiliary fibre in III.2.5. The stable restriction is specified by evaluations. -/
structure TransferRestriction (A : CompactInclusion X H)
    (m : LocalMatching X Y) (n : LocalMatching H Z) where
  row : m.N.rows Y.E → n.N.rows Z.E
  det : m.N.det = n.N.det
  locus : ∀ δ, A.j '' m.N.locus Y.E δ.val = n.N.locus Z.E (row δ).val
  factor : ∀ δ (x : rationalPoints X.G), x ∈ m.N.locus Y.E δ.val →
    m.N.extend Y.E m.A.Δ δ.val x = n.N.extend Z.E n.A.Δ (row δ).val (A.j x)
  res : Z.tests.Q →ₗ[ℂ] Y.tests.Q
  stable : ∀ δ v, Y.tests.eval δ.val (res v) = Z.tests.eval (row δ).val v

set_option maxHeartbeats 1600000 in
/-- Matching rows and transfer commute with restriction, independently of
the representatives chosen in the two correspondence loci. -/
def TransferRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X H : SourceSpace F} {Y Z : StableSpace F}
    {A : CompactInclusion X H} {m : LocalMatching X Y} {n : LocalMatching H Z}
    (B : TransferRestriction A m n) (D : TestRestriction X H), D.j = A.j →
    (∀ (f : H.tests.Test) (δ : m.N.rows Y.E), m.rows.row δ (D.test f) = n.rows.row (B.row δ) f) ∧
    ∀ (T : X.tests.Q →ₗ[ℂ] Y.tests.Q) (U : H.tests.Q →ₗ[ℂ] Z.tests.Q),
      m.rows.IsTransfer T → n.rows.IsTransfer U → ∀ v, T (D.res v) = B.res (U v)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.TransferRestrictionStatement
