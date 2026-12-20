import Langlands.Endoscopy.CoTempered.DiagramSpecialization

/-! # Regularity of the composites at the marked parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
universe g r

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace Charts
variable {F : ℂ → Fiber.{g,r} G} (H : Charts F)

/-- A trivialization respecting the action of one open subgroup. -/
def Equivariant (K : OpenSubgroup G) (A : ℂ → Inducing.{g,r} G)
    (U : ∀ s, (A 0).Sec ≃ₗ[ℂ] (A s).Sec) : Prop :=
  ∀ s (k : K) f, U s ((A 0).act k.val f) = (A s).act k.val (U s f)

/-- Coefficient regularity of a single operator at zero. -/
def Holomorphic (A B : ℂ → Inducing.{g,r} G)
    (U : ∀ s, (A 0).Sec ≃ₗ[ℂ] (A s).Sec) (V : ∀ s, (B 0).Sec ≃ₗ[ℂ] (B s).Sec)
    (T : ∀ s, (A s).act.IntertwiningMap (B s).act) : Prop :=
  ∀ f (l : Module.Dual ℂ (B 0).Sec), AnalyticAt ℂ (fun s => l ((V s).symm (T s (U s f)))) 0

/-- Additional charts for the regular arrows. Both inclusions of the
maximal induction are constant in these coordinates. -/
structure Intermediate where
  K : OpenSubgroup G
  one : ∀ s, (F 0).left.P₁.Sec ≃ₗ[ℂ] (F s).left.P₁.Sec
  zero : ∀ s, (F 0).left.P₀.Sec ≃ₗ[ℂ] (F s).left.P₀.Sec
  two' : ∀ s, (F 0).wP₂.Sec ≃ₗ[ℂ] (F s).wP₂.Sec
  one' : ∀ s, (F 0).right.P₁.Sec ≃ₗ[ℂ] (F s).right.P₁.Sec
  sortedK : Equivariant K (fun s => (F s).P₂) H.sorted
  sourceK : Equivariant K (fun s => (F s).I) H.source
  oneK : Equivariant K (fun s => (F s).left.P₁) one
  twoK' : Equivariant K (fun s => (F s).wP₂) two'
  oneK' : Equivariant K (fun s => (F s).right.P₁) one'
  left : ∀ s f, (F s).left.includeImage (H.source s f) = zero s ((F 0).left.includeImage f)
  right : ∀ s f, H.bottom s ((F s).right.includeImage f) = (F 0).right.includeImage (H.target s f)

variable {H}

/-- The five regular arrows of Step 2 and the normalized maximal map. -/
def Intermediate.RegularArrows (U : H.Intermediate) : Prop :=
  Holomorphic (fun s => (F s).P₂) (fun s => (F s).left.P₁)
    H.sorted U.one (fun s => (F s).left.reorder) ∧
  Holomorphic (fun s => (F s).left.P₁) (fun s => (F s).left.P₀)
    U.one U.zero (fun s => (F s).left.long) ∧
  Holomorphic (fun s => (F s).P₂) (fun s => (F s).wP₂)
    H.sorted U.two' (fun s => (F s).sorted) ∧
  Holomorphic (fun s => (F s).wP₂) (fun s => (F s).right.P₁)
    U.two' U.one' (fun s => (F s).right.reorder) ∧
  Holomorphic (fun s => (F s).right.P₁) (fun s => (F s).right.P₀)
    U.one' (fun s => (H.bottom s).symm) (fun s => (F s).right.long) ∧
  Holomorphic (fun s => (F s).I) (fun s => (F s).wI)
    H.source (fun s => (H.target s).symm) (fun s => (F s).maximal)

end Charts

/-- Admissibility for the four spaces through which we compose at zero. -/
def Fiber.AdmissibleSteps (F : Fiber.{g,r} G) : Prop :=
  IsAdmissible F.left.P₁.act ∧ IsAdmissible F.I.act ∧
  IsAdmissible F.wP₂.act ∧ IsAdmissible F.right.P₁.act

/-- Only the intermediate spaces in the products require admissibility. -/
def DiagramRegularityStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {F : ℂ → Fiber.{g,r} G} (H : Charts F) (U : H.Intermediate),
    (F 0).AdmissibleSteps → U.RegularArrows → H.Regular

end Langlands.Endoscopy.CoTempered.MainDiagram
