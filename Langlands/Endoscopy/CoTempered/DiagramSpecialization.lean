import Langlands.Endoscopy.CoTempered.MainDiagram

/-! # Specializing the classical intertwining diagram through its image -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology
open Langlands.Endoscopy.LocalFactor

universe g r

/-- The two columns, before identifying Weyl translates with the original
inducing representations. `maximal` uses the Arthur normalization. -/
structure Fiber (G : Type g) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] where
  P₂ : Inducing.{g,r} G
  I : Inducing.{g,r} G
  wP₂ : Inducing.{g,r} G
  wI : Inducing.{g,r} G
  left : Column P₂ I
  right : Column wP₂ wI
  sorted : P₂.act.IntertwiningMap wP₂.act
  maximal : I.act.IntertwiningMap wI.act

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace Fiber
variable (F : Fiber.{g,r} G)

/-- The dotted arrow has its own domain of regularity. -/
abbrev Bottom := F.left.P₀.act.IntertwiningMap F.right.P₀.act

/-- The unpaired, L-normalized rectangle after restriction to the line
at a regular parameter. -/
def Upper (B : F.Bottom) : Prop :=
  ∀ f, B (F.left.long (F.left.reorder f)) = F.right.long (F.right.reorder (F.sorted f))

/-- Before multiplying by normalizers, the two integrals agree on the
included image. `a` and `b` are the full normalizers including lambda. -/
def RawComparison (B : F.Bottom) (a b : ℂ) : Prop :=
  ∃ (J : F.I.act.IntertwiningMap F.wI.act) (J₀ : F.Bottom),
    (∀ f, F.maximal f = a • J f) ∧ (∀ f, B f = b • J₀ f) ∧
    ∀ f, J₀ (F.left.includeImage f) = F.right.includeImage (J f)

/-- The isomorphisms of the Weyl-translated models at zero, with the
paired extension at the maximal Levi. -/
structure Identification where
  atTwo : Representation.Equiv F.wP₂.act F.P₂.act
  atOne : Representation.Equiv F.right.P₁.act F.left.P₁.act
  atMaximal : Representation.Equiv F.wI.act F.I.act

namespace Identification
variable {F} (e : F.Identification)

abbrev top := e.atTwo.toIntertwiningMap.comp F.sorted
abbrev paired := e.atMaximal.toIntertwiningMap.comp F.maximal

/-- Two naturality statements for induction of the Levi isomorphisms. -/
def Natural : Prop :=
  (∀ f, e.atOne (F.right.reorder f) = F.left.reorder (e.atTwo f)) ∧
  ∀ f, e.atMaximal (F.right.quotient f) = F.left.quotient (e.atOne f)

end Identification
end Fiber

/-- Trivializations of the two source spaces and of the output spaces
of the two right-hand inclusions. They need only be linear. -/
structure Charts (F : ℂ → Fiber.{g,r} G) where
  sorted : ∀ s, (F 0).P₂.Sec ≃ₗ[ℂ] (F s).P₂.Sec
  source : ∀ s, (F 0).I.Sec ≃ₗ[ℂ] (F s).I.Sec
  target : ∀ s, (F s).wI.Sec ≃ₗ[ℂ] (F 0).wI.Sec
  bottom : ∀ s, (F s).right.P₀.Sec ≃ₗ[ℂ] (F 0).right.P₀.Sec
  sorted_zero : ∀ v, sorted 0 v = v
  source_zero : ∀ v, source 0 v = v
  target_zero : ∀ v, target 0 v = v
  bottom_zero : ∀ v, bottom 0 v = v

namespace Charts
variable {F : ℂ → Fiber.{g,r} G} (H : Charts F)

/-- Test the two regular composites and the maximal operator followed by
inclusion. No regularity of the dotted arrow on its full domain is needed. -/
def Regular : Prop :=
  (∀ f (l : Module.Dual ℂ (F 0).wI.Sec),
    AnalyticAt ℂ (fun s => l (H.target s ((F s).maximal ((F s).left.vertical (H.sorted s f))))) 0) ∧
  (∀ f (l : Module.Dual ℂ (F 0).wI.Sec),
    AnalyticAt ℂ (fun s => l (H.target s ((F s).right.vertical ((F s).sorted (H.sorted s f))))) 0) ∧
  ∀ f (l : Module.Dual ℂ (F 0).right.P₀.Sec),
    AnalyticAt ℂ (fun s => l (H.bottom s
      ((F s).right.includeImage ((F s).maximal (H.source s f))))) 0

/-- The continued arrow on the image of the maximal induction, tested
on sections constant in the maximal chart. -/
def OnImage (B : ∀ s, (F s).Bottom) (c : ℂ) : Prop :=
  ∀ f (l : Module.Dual ℂ (F 0).right.P₀.Sec),
    ExtendsAtZero (fun s => l (H.bottom s (B s ((F s).left.includeImage (H.source s f)))))
      (l (c⁻¹ • (F 0).right.includeImage ((F 0).maximal f)))

end Charts

/-- Specialization from the unpaired L-rectangle, the common raw integral,
and the normalizers factored into a common unit on the punctured disc
and the two tensor factors. -/
def SpecializationStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (F : ℂ → Fiber.{g,r} G) (H : Charts F) (B : ∀ s, (F s).Bottom)
    (a b common num den : ℂ → ℂ) (e : (F 0).Identification),
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), (F s).Upper (B s)) →
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), (F s).RawComparison (B s) (a s) (b s)) →
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), a s = common s * num s ∧ b s = common s * den s ∧
      common s ≠ 0 ∧ num s ≠ 0 ∧ den s ≠ 0) →
    H.Regular → Function.Injective (F 0).maximal →
    (∃ f, (F 0).left.vertical f ≠ 0) →
    (∃ f, (F 0).left.vertical (e.top f) ≠ 0) → e.Natural →
    let ratio := fun s => num s / den s
    Commutes e.top e.paired (F 0).left.vertical ratio ∧
    ∃ c, ExtendsAtZero ratio c ∧ c ≠ 0 ∧ H.OnImage B c ∧
      ∀ f, (F 0).right.vertical ((F 0).sorted f) = c⁻¹ • (F 0).maximal ((F 0).left.vertical f)

end Langlands.Endoscopy.CoTempered.MainDiagram
