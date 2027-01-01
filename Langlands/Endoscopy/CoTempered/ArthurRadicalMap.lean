import Langlands.Endoscopy.CoTempered.ArthurComparison

/-! # The Weyl quotient along a homomorphism of radicals -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining MeasureTheory

universe g h d

namespace ArthurSection
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} {w : Lift D D}
    {H : Type h} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {E : Parabolic H} {v : Lift E E}

/-- Both measures are given in the same radical coordinates. A point of the
coordinate space supplies a representative in the smaller radical. -/
def CommonMeasure (C : ArthurSection D w.pullback) (B : ArthurSection E v.pullback)
    (j : H →* G) (rad : ∀ n : E.N, j n ∈ D.N) : Prop :=
  letI := C.measurable
  letI := B.measurable
  BorelSpace (WeylQuotient D.N w.pullback.N 1) ∧
  BorelSpace (WeylQuotient E.N v.pullback.N 1) ∧
  ∃ (Ω : Type d) (_ : MeasurableSpace Ω) (μ : Measure Ω) (y : Ω → E.N),
    let small := fun t => v.transports_pullback.quotient.symm (Quotient.mk _ (y t))
    let large := fun t => w.transports_pullback.quotient.symm
      (Quotient.mk _ (⟨j (y t),rad (y t)⟩ : D.N))
    Measurable small ∧ B.μ = μ.map small ∧ C.μ = μ.map large

end ArthurSection

/-- A parabolic correction of the Weyl representative suffices for descent to
the left quotient. Common coordinates give compatibility of the measures. -/
def ArthurRadicalMapStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} (w : Lift D D)
    {H : Type h} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {E : Parabolic H} (v : Lift E E)
    (j : H →* G) (rad : ∀ n : E.N, j n ∈ D.N) (p : D.P),
    Continuous j → w.rep⁻¹ = p.val * j v.rep⁻¹ →
    ∃! ι : v.domain → w.domain, Continuous ι ∧
      (∀ n : E.N, ι (Quotient.mk _ n) = Quotient.mk _ (⟨j n,rad n⟩ : D.N)) ∧
      ∀ (C : ArthurSection D w.pullback) (B : ArthurSection E v.pullback),
        C.CommonMeasure.{g,h,d} B j rad →
        letI := C.measurable
        letI := B.measurable
        MeasurePreserving (w.transports_pullback.quotient.symm ∘ ι ∘
          v.transports_pullback.quotient) B.μ C.μ

end Langlands.Endoscopy.CoTempered
