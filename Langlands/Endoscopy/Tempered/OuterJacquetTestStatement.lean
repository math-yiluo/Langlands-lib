import Langlands.Endoscopy.Tempered.ClassicalGenericActionStatement
import Langlands.Endoscopy.Outer.WhittakerTraceStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory GenericIntertwining Whittaker

universe g v

/-- Compare the two continued Jacquet functionals on a common section.
If the parabolic is inside the subgroup, translation to the other component
separates the two functionals. -/
def OuterJacquetTestStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {U H : Subgroup G} (C C' : JacquetCell U) (χ : U →* ℂˣ)
    (P Q : Parabolic G) (ε : Conjugator P Q) (q : C.domain ≃ₜ* C'.domain),
    U ≤ H → ε.rep ∉ H → C.long ∈ H → Outer.Preserves ε.rep U χ →
    C'.long = ε.rep * C.long * ε.rep⁻¹ →
    (∀ n, (q n : G) = ε.rep * (n : G) * ε.rep⁻¹) → MeasurePreserving q C.μ C'.μ →
    IsClosed (P.P : Set G) → IsClosed (C.domain : Set G) →
    Topology.IsOpenEmbedding (fun b : P.P × C.domain => (b.1 : G) * C.long⁻¹ * (b.2 : G)) →
    IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) →
    ∀ (τ σ : Representation ℂ P.M V) (e : τ.Equiv σ) (ω : Module.Dual ℂ V)
      (Λ : functionals U χ (P.ind σ)) (Λ' : functionals U χ (Q.ind (ε.toLift.act τ))),
    IsSmooth (τ.comp P.split.projection) → ω ≠ 0 → ω.comp e.toLinearMap = ω →
    JacquetValue C χ P σ ω Λ → JacquetValue C' χ Q (ε.toLift.act τ) ω Λ' →
    ∃ f : P.sections τ, Λ.val (P.map e f) ≠ 0 ∧
      Λ.val (P.map e f) = Λ'.val (ε.left τ (P.ind τ ε.rep f)) ∧
      (P.P ≤ H → Λ.val (P.map e (P.ind τ ε.rep f)) = 0 ∧ Λ'.val (ε.left τ f) = 0)

end Langlands.Endoscopy.Tempered
