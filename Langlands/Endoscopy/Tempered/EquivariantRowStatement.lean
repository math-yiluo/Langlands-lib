import Langlands.Endoscopy.Tempered.FrameMassStatement
import Langlands.Endoscopy.Tempered.WhittakerRayStatement

/-! # Changing the group and Lie coordinates of a measured orbital row -/

namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis

universe i o k

/-- Equivariant linear coordinates preserve the orbital integrals with
transported measures. Stabilizer masses and regular slices computed in
these coordinates pull back to the given terms, for all weights at once. -/
def EquivariantRowStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    {Y Z : Type} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
    [MulAction G Y] [AddCommGroup Z] [Module F Z] [TopologicalSpace Z] [IsModuleTopology F Z]
    [MulAction H Z] (b : G ≃ₜ* H) (L : Y ≃L[F] Z),
    (∀ g : G, ∀ y, L (g • y) = b g • L y) → ∀ A : OrbitRow μ Y,
    ∃ T : Fin A.count → OrbitTerm (μ.map b) Z,
      (∀ j, (T j).x = L (A.term j).x ∧ (T j).weight = (A.term j).weight ∧
        (∀ φ, (T j).integral φ = (A.term j).integral (Hecke.TestFunction.pullback L.toHomeomorph φ)) ∧
        ∀ {B B' : Type} [Zero B] [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
          [Zero B'] [TopologicalSpace B'] [MeasurableSpace B'] [BorelSpace B']
          (p : B ≃ₜ B') (db : Measure B) (db' : Measure B')
          (e : Y → G) (C : B → Y) (e' : Z → H) (C' : B' → Z) (m : ℂ),
          p 0 = 0 → db.map p = db' → (∀ v, b (e (C v)) = e' (C' (p v))) →
          (T j).FrameMass e' C' db' m → (A.term j).FrameMass e C db m) ∧
      ∀ {I : Type i} {O : Type o} (D : CharacterGerm.{i,0,o,k} I Y O)
        (D' : CharacterGerm.{i,0,o,k} I Z O) (s : Fˣ) (Δ : O → ℂ) (w : Fin A.count → ℂ),
        D.dim = D'.dim → (∀ r φ, D'.regular r φ = D.regular r (Hecke.TestFunction.pullback L.toHomeomorph φ)) →
        ((OrbitRow.mk A.count T).withWeights w).RegularSlices D' s Δ →
        (A.withWeights w).RegularSlices D s Δ

end Langlands.Endoscopy.Tempered
