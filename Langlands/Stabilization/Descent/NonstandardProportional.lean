import Langlands.Stabilization.Descent.NonstandardNormalization

/-! # Proportional maps between fixed pinned groups -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard Endoscopy.Weighted
open scoped Local

universe u

variable {F : Type} [Field F] [NumberField F] {A B : Pinned F} {T : Triple A B}
  {V : Finset (Place F)}

namespace Presentation

/-- The second family need only use the same ambient group identifications
and the same embeddings of the geometric fields. -/
structure Parallel (R : Presentation.{u} T V) (T' : Triple A B) where
  triple : ∀ v, Triple (R.P v) (R.Q v)
  common : ∀ v, ∃ (s : Specialization T (R.D.triple v)) (t : Specialization T' (triple v)),
    t.embedding = s.embedding ∧ t.first.group = s.first.group ∧ t.second.group = s.second.group ∧
    t.first.group = R.C.identify v ∧ t.second.group = R.E.identify v

namespace Parallel

variable {R : Presentation.{u} T V} {T' : Triple A B} (L : R.Parallel T')

abbrev Rows := ∀ v, Data (L.triple v) (R.D.dg v) (R.D.dh v)

def comparison (e : L.Rows) : Comparison R.P R.Q :=
  ⟨L.triple, R.D.dg, R.D.dh, e⟩

def replacement (e : L.Rows) (l : (L.comparison e).LocalConditions) : Presentation.{u} T' V where
  U := R.U
  W := R.W
  P := R.P
  Q := R.Q
  C := R.C
  E := R.E
  D := L.comparison e
  specialize v := by
    obtain ⟨_, t, _, _, _, a, b⟩ := L.common v
    exact ⟨t, a, b⟩
  localData := l
  source := R.source
  target := R.target

end Parallel
end Presentation

/-- VI.5.7 for two given triples and separate specializations in common
coordinates. The homothety need only be checked on global cocharacters. -/
def NonstandardProportionalStatement : Prop :=
  (∀ (F K : Type) [Field F] [Field K] [Algebra F K] (A B : DiagramPinned F K)
    (T T' : Triple A B) (q : ℚ),
    (Scaled T T' q ↔ ∀ y, T'.j.push y = q • T.j.push y) ∧
    (Scaled T T' q ↔ T'.τ = T.τ ∧ ∀ i, T'.b i = q * T.b i) ∧
    (Scaled T T' 1 ↔ T' = T)) ∧
  ∀ (F : Type) [Field F] [NumberField F] (A B : Pinned F) (T T' : Triple A B)
    (q : ℚ), (∀ y, T'.j.push y = q • T.j.push y) →
    inductionBound T' = inductionBound T ∧
    ∀ (V : Finset (Place F)), GoodPlaces T V → GoodPlaces T' V →
      (Nonempty B.datum.I → 0 < q ∧ ∀ v : FinitePlace F,
        (Sum.inr v : Place F) ∉ V → IsScaleUnit v q) ∧
      ∀ (R : Presentation.{u} T V) (L : R.Parallel T'),
        (∀ v, Scaled (R.D.triple v) (L.triple v) q) ∧ L.Rows ∧
        ∀ e : L.Rows, (L.comparison e).LocalConditions ∧
          ∀ l : (L.comparison e).LocalConditions,
            (∀ X : R.Rescaling, X.q = q → T' ≠ T → X.Geometric) →
            (R.Conclusion ↔ (L.replacement e l).Conclusion)

end Langlands.Stabilization.Descent.Nonstandard
