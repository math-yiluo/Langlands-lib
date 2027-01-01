import Langlands.Endoscopy.CoTempered.ArthurRadicalMap
import Langlands.Endoscopy.GenericIntertwining.QuotientHaar

/-! # Calibration of two Weyl measures on a compact orbit -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining MeasureTheory QuotientIntegration
open scoped ENNReal
universe g h

namespace ArthurSection
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} {w : Lift D D}
    {H : Type h} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {E : Parabolic H} {v : Lift E E}

/-- The measure read in Weyl coordinates. -/
def weylMeasure (C : ArthurSection D w.pullback) : @Measure w.domain (borel w.domain) :=
  letI := C.measurable
  letI := borel w.domain
  C.μ.map w.transports_pullback.quotient

/-- Right invariance in Weyl coordinates and a prescribed compact orbit mass. -/
def Calibrated (C : ArthurSection D w.pullback) (K : OpenSubgroup D.N) (m : ℝ≥0∞) : Prop :=
  letI := C.measurable
  letI := borel w.domain
  BorelSpace (WeylQuotient D.N w.pullback.N 1) ∧
    (∀ n : D.N, MeasurePreserving (rightTranslate w.kernel n) C.weylMeasure C.weylMeasure) ∧
    C.weylMeasure (leftQuotientMap w.kernel '' (K : Set D.N)) = m

/-- Algebraic tests for a quotient isomorphism and matching compact orbits.
Both covering tests are modulo the ambient intersection. -/
structure OrbitData (C : ArthurSection D w.pullback) (B : ArthurSection E v.pullback)
    (j : H →* G) (rad : ∀ n : E.N, j n ∈ D.N) : Prop where
  reflect : ∀ n : E.N, (⟨j n,rad n⟩ : D.N) ∈ w.kernel → n ∈ v.kernel
  cover : ∀ x : D.N, ∃ n : E.N, x * (⟨j n,rad n⟩ : D.N)⁻¹ ∈ w.kernel
  limit : Jacquet.Localization.IsLimitOfCompactSubgroups E.N
  mass : ∃ (K : OpenSubgroup D.N) (J : OpenSubgroup E.N) (m : ℝ≥0∞),
    IsCompact (K : Set D.N) ∧ IsCompact (J : Set E.N) ∧ m ≠ 0 ∧ m ≠ ⊤ ∧
    C.Calibrated K m ∧ B.Calibrated J m ∧
    (∀ n : E.N, n ∈ J → (⟨j n,rad n⟩ : D.N) ∈ K) ∧
    ∀ x : D.N, x ∈ K → ∃ n : E.N, n ∈ J ∧ x * (⟨j n,rad n⟩ : D.N)⁻¹ ∈ w.kernel

end ArthurSection

/-- The homomorphism gives a homeomorphism on Weyl quotients. One compact orbit
calibrates the comparison in pullback coordinates and supplies common coordinates. -/
def ArthurOrbitMeasureStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] {D : Parabolic G} {w : Lift D D}
    {H : Type h} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] [T2Space H] [SecondCountableTopology H]
    {E : Parabolic H} {v : Lift E E}
    (C : ArthurSection D w.pullback) (B : ArthurSection E v.pullback)
    (j : H →* G) (rad : ∀ n : E.N, j n ∈ D.N) (p : D.P),
    Continuous j → w.rep⁻¹ = p.val * j v.rep⁻¹ → C.OrbitData B j rad →
    C.CommonMeasure.{g,h,h} B j rad ∧
    ∃ ι : v.domain ≃ₜ w.domain,
      (∀ n : E.N, ι (Quotient.mk _ n) = Quotient.mk _ (⟨j n,rad n⟩ : D.N)) ∧
      letI := C.measurable
      letI := B.measurable
      MeasurePreserving (w.transports_pullback.quotient.symm ∘ ι ∘
        v.transports_pullback.quotient) B.μ C.μ

end Langlands.Endoscopy.CoTempered
