import Langlands.Endoscopy.CoTempered.ArthurSection
import Langlands.Endoscopy.CoTempered.MaximalReflection
import Langlands.Endoscopy.GenericIntertwining.LeviExpansion

noncomputable section
namespace Langlands.Endoscopy.Tempered
open GenericIntertwining CoTempered Filter
open scoped _root_.Topology

universe g r

/-- Identify the regular common-Levi entry on the Arthur line from an
accumulating overlap of convergence and the normalized compact picture. -/
def RegularEntryStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {D : Parabolic G} {Q : LeviParabolic D.M} (C : ArthurSection D Q)
    (π : ℂ → Representation ℂ D.M V) (F : SameLeviFamily D.M (π 0)),
    IsClosed (D.M : Set G) → IsSmooth (π 0) →
    MaximalReflection.IsLine (D := D) π C.direction →
    (∀ f : D.sections (π 0), ∃ h : ∀ z, D.sections (π z), D.toLevi.Flat C.K π h ∧ h 0 = f) →
    (∀ x : G, ∃ (p : Q.P) (k : C.K), x = p.val * k.val) →
    C.Regular (π 0) F →
    ∀ (S : Set (LeviParabolic D.M)) (J : ∀ z, SameLeviFamily D.M (π z))
      (r₀ : ℂ → LeviParabolic D.M → LeviParabolic D.M → ℂ)
      (R : SameLeviFamily D.M (π 0)),
    D.toLevi ∈ S → Q ∈ S →
    D.toLevi.MeromorphicEntry Q C.K π (fun z => J z D.toLevi Q) →
    Meromorphic (fun z => (r₀ z D.toLevi Q)⁻¹) →
    (∃ s : ℂ, ∃ᶠ z in 𝓝[≠] s, z ∈ C.region ∧ (r₀ z D.toLevi Q)⁻¹ = C.factor z ∧
      letI := C.measurable
      D.toLevi.Realizes Q (π z) C.μ (J z D.toLevi Q)) →
    SameLeviFamily.IsNormalizedValue C.K S π J r₀ 0 R →
      F D.toLevi Q = R D.toLevi Q

end Langlands.Endoscopy.Tempered
