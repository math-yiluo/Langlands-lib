import Langlands.Endoscopy.Tempered.ArthurCellStatement
import Langlands.Endoscopy.Tempered.OuterEquationApplication
import Langlands.Endoscopy.GenericIntertwining.ResidualOperator

noncomputable section
namespace Langlands.Endoscopy.Tempered
open GenericIntertwining CoTempered Whittaker
open Filter InversionProduct SignedPermutation ClassicalTable
open Langlands.LocalFactor.CommonClosure
open scoped _root_.Topology

universe g r l

/-- Apply the pinned steps directly for the identity translate, or undo
left translation to test the residual lift on the conjugate parabolic. -/
def TranslatedSteps {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {m p : ℕ} [Fact p.Prime]
    {F : PadicField.{l} p} {E : LocalFactor.CommonClosure.Extension F}
    (x : PairAssembly.{l,l} F E m) (d : Direction m) (σ : SignedPermutation m)
    (z : ℂ) (δ : G) {U : Subgroup G} {χ : U →* ℂˣ} {D : Parabolic G} (w : Lift D D)
    (π : Representation ℂ D.M V) (J : (D.ind π).IntertwiningMap (D.ind (w.act π)))
    (Ω : functionals U χ (D.ind π)) (Ωw : functionals U χ (D.ind (w.act π))) : Prop :=
  (δ = 1 ∧ x.PinnedSteps (w := w) d σ z ⟨π, J, Ω, Ωw⟩) ∨
    ∃ h : Outer.Preserves δ⁻¹ U χ,
      let ε := D.conjugator δ
      x.PinnedSteps (w := ε.residual w) d σ z
        ⟨ε.toLift.act π, ε.untranslate w π J, D.conjFunctional δ h Ω,
          functionalsComap (D.map ((ε.factor w).align π)) Ωw⟩

/-- The two continuations use the same cell and inducing functional.
Only the rank-one comparisons involve the change of parabolic. -/
def ArthurTranslation {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (σ : SignedPermutation m) (δ : G) {U : Subgroup G} (χ : U →* ℂˣ)
    (B : JacquetCell U) {D : Parabolic G} (w : Lift D D) (τ : Representation ℂ D.M V)
    (C : ArthurSection D w.pullback) (lam : ℂˣ) (ω : Module.Dual ℂ V) : Prop :=
  w.rep ∈ C.K ∧ δ ∈ C.K ∧ B.long ∈ C.K ∧
  ∃ (p : ℕ) (_hp : Fact p.Prime) (F : PadicField.{l} p)
    (E : LocalFactor.CommonClosure.Extension F) (x : PairAssembly.{l,l} F E m)
    (d : Direction m) (roots : List (Root m)) (A : ArthurLine (InversionField F E))
    (π : ℂ → Representation ℂ D.M V) (J : ∀ z, SameLeviFamily D.M (π z))
    (y : w.JacquetLine C.K π),
    π 0 = τ ∧ MaximalReflection.IsLine (D := D) π C.direction ∧
    y.U = U ∧ HEq y.ρ χ ∧ HEq y.left B ∧ y.right = y.left ∧
    y.ω = ω ∧ y.ωw = y.ω ∧
    A.Decomposes roots (x.line d) ∧ x.Transport σ ∧ roots.Nodup ∧
    roots.toFinset = inversions σ ∧ A.weyl x.lam = lam ∧
    A.epsilon 0 (1/2) = C.epsilon 0 (1/2) ∧
    AnalyticAt ℂ (fun z => A.epsilon z (1/2)) 0 ∧
    D.toLevi.MeromorphicEntry w.pullback C.K π (fun z => J z D.toLevi w.pullback) ∧
    (let c := fun z => LocalFactor.arthurGamma (A.L z) (A.epsilon z) 0 / A.epsilon z (1/2)
     Meromorphic c ∧ ∃ t : ℂ, ∃ᶠ z in 𝓝[≠] t, z ∈ C.region ∧ c z = C.factor z ∧
       letI := C.measurable
       D.toLevi.Realizes w.pullback (π z) C.μ (J z D.toLevi w.pullback)) ∧
    ∃ s ∈ y.S, ∃ᶠ z in 𝓝[≠] s, TranslatedSteps x d σ z δ w (π z)
      (w.normalizedOperator (π z) (J z) 1) (y.Ω z) (y.Ωw z)

/-- Translation on the source of the actual regular entry. -/
def ArthurTranslationStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (σ : SignedPermutation m) (δ : G) {U : Subgroup G} (χ : U →* ℂˣ)
    (B : JacquetCell U) {D : Parabolic G} (w : Lift D D) (τ : Representation ℂ D.M V)
    (C : ArthurSection D w.pullback) (lam : ℂˣ) (ω : Module.Dual ℂ V)
    (T : SameLeviFamily D.M τ),
    IsClosed (D.M : Set G) → IsSmooth τ → C.Regular τ T → C.epsilon 0 (1/2) ≠ 0 →
    ArthurTranslation.{g,r,l} σ δ χ B w τ C lam ω →
    ∃ (Λ : functionals U χ (D.ind τ)) (Λw : functionals U χ (D.ind (w.act τ))),
      JacquetValue B χ D τ ω Λ ∧ JacquetValue B χ D (w.act τ) ω Λw ∧
      ∀ f : D.sections τ, Λw.val (w.normalizedOperator τ T (C.epsilon 0 (1/2) / (lam : ℂ)) f) =
        Λ.val (D.ind τ δ⁻¹ f)

end Langlands.Endoscopy.Tempered
