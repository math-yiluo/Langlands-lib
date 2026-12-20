import Langlands.Endoscopy.Tempered.OrbitCellStatement
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart

/-! # Factorization and translation on small exponential lattices -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open NormedSpace

universe f g y v

/-- On sufficiently small homothetic copies of a compact open additive subgroup,
an exponential chart carries additive cosets to left cosets and allows ordered
factorization along the image and kernel of a lattice-preserving projection. -/
def ExponentialFactorStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
    {A : Type v} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [CompleteSpace Y]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (L : AddSubgroup Y) (q : Y →L[F] Y),
    Topology.IsEmbedding i → 0 ∈ e.source → e 0 = 1 →
    (∀ x ∈ e.source, ρ (e x) = exp (i x)) →
    IsOpen (L : Set Y) → IsCompact (L : Set Y) →
    (∀ x, q (q x) = q x) → (∀ x ∈ L, q x ∈ L) →
    ∃ V ∈ 𝓝 (0 : Y), V ⊆ e.source ∧ ∀ t : Fˣ,
      let B := scaledSubgroup L t
      (B : Set Y) ⊆ V →
      (∀ x ∈ V, (fun y => x + y) '' (B : Set Y) ⊆ e.source ∧
        (fun y => e (x + y)) '' (B : Set Y) = (fun y => e x * e y) '' (B : Set Y)) ∧
      (∀ x ∈ B, ∃ r ∈ B, ∃ s ∈ B, q r = r ∧ q s = 0 ∧ e x = e r * e s)

end Langlands.Endoscopy.Tempered
