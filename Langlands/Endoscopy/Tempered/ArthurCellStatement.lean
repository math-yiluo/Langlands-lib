import Langlands.Endoscopy.Tempered.PinnedCellStatement
import Langlands.Endoscopy.CoTempered.ArthurSection
import Langlands.Endoscopy.CoTempered.MaximalReflection
import Langlands.Endoscopy.GenericIntertwining.TestedEntry

noncomputable section
namespace Langlands.Endoscopy.Tempered
open GenericIntertwining CoTempered Whittaker
open Filter InversionProduct SignedPermutation ClassicalTable
open Langlands.LocalFactor.CommonClosure
open scoped _root_.Topology

universe g r l

/-- Rank-one data for an Arthur section. Both Jacquet integrals use the
same inducing functional and cell. The two accumulating sets can differ. -/
def ArthurCell {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (σ : SignedPermutation m) (U : Subgroup G) (χ : U →* ℂˣ)
    {D : Parabolic G} (w : Lift D D) (τ : Representation ℂ D.M V)
    (C : ArthurSection D w.pullback) (lam : ℂˣ)
    (L : Submodule ℂ (Module.Dual ℂ V)) : Prop :=
  IsSmooth (τ.comp D.split.projection) ∧ IsClosed (D.P : Set G) ∧ w.rep ∈ C.K ∧
  ∃ B : JacquetCell U, IsClosed (B.domain : Set G) ∧
    Topology.IsOpenEmbedding (fun b : D.P × B.domain => (b.1 : G) * B.long⁻¹ * (b.2 : G)) ∧
    IsOpen ((χ.comp (Subgroup.inclusion B.le)).ker : Set B.domain) ∧ B.long ∈ C.K ∧
    ∀ ω : L, ω.val ≠ 0 →
    ∃ (p : ℕ) (_hp : Fact p.Prime) (F : PadicField.{l} p)
      (E : LocalFactor.CommonClosure.Extension F) (x : PairAssembly.{l,l} F E m)
      (d : Direction m) (roots : List (Root m)) (A : ArthurLine (InversionField F E))
      (π : ℂ → Representation ℂ D.M V) (J : ∀ z, SameLeviFamily D.M (π z))
      (y : w.JacquetLine C.K π),
      π 0 = τ ∧ MaximalReflection.IsLine (D := D) π C.direction ∧
      y.U = U ∧ HEq y.ρ χ ∧ HEq y.left B ∧ y.right = y.left ∧
      y.ω = ω.val ∧ y.ωw = y.ω ∧
      A.Decomposes roots (x.line d) ∧ x.Transport σ ∧ roots.Nodup ∧
      roots.toFinset = inversions σ ∧ A.weyl x.lam = lam ∧
      A.epsilon 0 (1/2) = C.epsilon 0 (1/2) ∧
      AnalyticAt ℂ (fun z => A.epsilon z (1/2)) 0 ∧
      D.toLevi.MeromorphicEntry w.pullback C.K π (fun z => J z D.toLevi w.pullback) ∧
      (let c := fun z => LocalFactor.arthurGamma (A.L z) (A.epsilon z) 0 / A.epsilon z (1/2)
       Meromorphic c ∧ ∃ t : ℂ, ∃ᶠ z in 𝓝[≠] t, z ∈ C.region ∧ c z = C.factor z ∧
         letI := C.measurable
         D.toLevi.Realizes w.pullback (π z) C.μ (J z D.toLevi w.pullback)) ∧
      ∃ s ∈ y.S, ∃ᶠ z in 𝓝[≠] s, x.PinnedSteps (w := w) d σ z
        ⟨π z, w.normalizedOperator (π z) (J z) 1, y.Ω z, y.Ωw z⟩

/-- The pinned equations for the actual regular entry follow from the
unnormalized expansion, Arthur integrals and two Jacquet continuations. -/
def ArthurCellStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (σ : SignedPermutation m) (U : Subgroup G) (χ : U →* ℂˣ)
    {D : Parabolic G} (w : Lift D D) (τ : Representation ℂ D.M V)
    (C : ArthurSection D w.pullback) (lam : ℂˣ)
    (L : Submodule ℂ (Module.Dual ℂ V)) (T : SameLeviFamily D.M τ),
    IsClosed (D.M : Set G) → IsSmooth τ → C.Regular τ T → C.epsilon 0 (1/2) ≠ 0 →
    ArthurCell.{g,r,l} σ U χ w τ C lam L →
    CellEquations U χ D w τ (w.normalizedOperator τ T (C.epsilon 0 (1/2) / (lam : ℂ))) L

end Langlands.Endoscopy.Tempered
