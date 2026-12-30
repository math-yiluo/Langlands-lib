import Langlands.Endoscopy.Classification.OutsideRoot
import Langlands.Endoscopy.Classification.OutsideFinite
import Langlands.Endoscopy.Classification.IdentityTensor

/-! # Tensoring the complementary factors -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis Hecke
open scoped Classical ComplexConjugate
set_option autoImplicit false
universe g r o k l

/-- A level at which a local distribution detects its normalized indicator.
The level can be prescribed for a spherical factor. -/
def LocalGroup.DetectsLevel (H : LocalGroup.{g}) (U : OpenSubgroup H.X)
    (D : H.IdentityTest → ℂ) : Prop :=
  ∃ (K : OpenSubgroup H.X) (hc : IsCompact (K : Set H.X)) (hi : K ≤ H.identity),
    K ≤ U ∧ D (H.levelTest K hc hi) ≠ 0

section Coordinates
variable {Y : Type k} [Group Y] [MeasurableSpace Y] {μ : Measure Y}
    {Z : Type l} [Group Z] [MeasurableSpace Z] {ν : Measure Z}
    {I : Type} [Fintype I] (H : I → LocalGroup.{g})

/-- Coordinates on the complement of the distinguished and auxiliary places.
The last factor can carry the archimedean test. The other factors have the
full Haar measure restricted to the specified open subgroup. -/
structure OutsideCoordinates (μ : Measure Y) (ν : Measure Z) where
  coord : Y →* ((∀ i, (H i).X) × Z)
  embedding : MeasurableEmbedding coord
  volume : MeasurePreserving coord μ ((Measure.pi fun i => (H i).identityMeasure).prod ν)

namespace OutsideCoordinates
variable {H} (A : OutsideCoordinates H μ ν)

def tensor (t : ∀ i, (H i).IdentityTest) (b : Z → ℂ) (y : Y) : ℂ :=
  (∏ i, (t i).val ((A.coord y).1 i)) * b (A.coord y).2

/-- Membership of tensor roots, tested only for normalized indicators inside
the allowed levels. -/
def Admits (S : OutsideSpace μ) (T : OutsideSpace ν) (U : ∀ i, OpenSubgroup (H i).X) : Prop :=
  ∀ (K : ∀ i, OpenSubgroup (H i).X) (hc : ∀ i, IsCompact (K i : Set (H i).X))
    (hi : ∀ i, K i ≤ (H i).identity), (∀ i, K i ≤ U i) → ∀ b : T.roots,
      A.tensor (fun i => (H i).levelTest (K i) (hc i) (hi i)) b.val ∈ S.roots

/-- The shifted origin on pure tensors in the product space. -/
def Factors (S : OutsideSpace μ) (T : OutsideSpace ν) (Λ : S.tests →ₗ[ℂ] ℂ)
    (D : ∀ i, (H i).IdentityTest → ℂ) (L : T.tests →ₗ[ℂ] ℂ) : Prop :=
  ∀ (t : ∀ i, (H i).IdentityTest) (b : T.tests), b ∈ T.products →
    ∀ s ∈ S.products, s.val = A.tensor t b.val → Λ s = (∏ i, D i (t i)) * L b

end OutsideCoordinates
end Coordinates

/-- Nonzero admissible finite factors admit detecting levels. Under product
coordinates, admissibility of the indicated roots and factorization, detection
at each level and on the remaining product span imply simultaneous detection. -/
def OutsideTensorStatement : Prop :=
  (∀ (H : LocalGroup.{g}) {J : Type o} [Fintype J] (V : J → SmoothRep.{0,g,r} ℂ H.X)
    (h : ∀ j, (V j).IsAdmissible) (j : J), Nontrivial (V j) → ∀ U : OpenSubgroup H.X,
    ∀ (c : ℂ), c ≠ 0 → H.DetectsLevel U (fun f => c * H.finiteSum V h f)) ∧
  (∀ {Y : Type k} [Group Y] [MeasurableSpace Y] {μ : Measure Y}
    {Z : Type l} [Group Z] [MeasurableSpace Z] {ν : Measure Z} [SigmaFinite ν]
    {I : Type} [Fintype I] (H : I → LocalGroup.{g}) [∀ i, SigmaFinite (H i).haar]
    (A : OutsideCoordinates H μ ν) (S : OutsideSpace μ) (T : OutsideSpace ν)
    (U : ∀ i, OpenSubgroup (H i).X) (Λ : S.tests →ₗ[ℂ] ℂ)
    (D : ∀ i, (H i).IdentityTest → ℂ) (L : T.tests →ₗ[ℂ] ℂ),
    A.Admits S T U → A.Factors S T Λ D L → (∀ i, (H i).DetectsLevel (U i) (D i)) →
    (∃ b ∈ T.products, L b ≠ 0) → ∃ s ∈ S.products, Λ s ≠ 0)

end Langlands.Endoscopy.Classification
