import Langlands.Endoscopy.Archimedean.TraceOccurrence
import Langlands.Representation.RealReductive.InducedRepresentation

/-! # Compact type bounds from lowest types of normalized induction -/

noncomputable section
open MeasureTheory Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe u v w a b r t p

/-- A length on the compact dual with finite sublevel sets up to equivalence. -/
structure TypeLength (A : Tests.{u,v}) where
  size : A.Types → ℝ
  congr : ∀ τ σ, Nonempty (τ.rep.Equiv σ.rep) → size τ = size σ
  proper : ∀ b : ℝ, ∃ s : Finset A.Types, ∀ τ, size τ ≤ b →
    ∃ σ ∈ s, Nonempty (σ.rep.Equiv τ.rep)

namespace TypeLength

variable {A : Tests.{u,v}} (L : TypeLength A)

/-- All occurring compact types of minimum length. -/
def lowest (C : CompactModel.{u,v,r} A) : Set A.Types :=
  {τ | Occurs (A := A) τ C.action ∧
    ∀ σ, Occurs (A := A) σ C.action → L.size τ ≤ L.size σ}

/-- A common lowest compact type determines the inducing label. -/
def Separates {I : Type*} (C : I → CompactModel.{u,v,r} A) : Prop :=
  ∀ i j τ, τ ∈ L.lowest (C i) → τ ∈ L.lowest (C j) → i = j

/-- At each label the given trace values can be matched using lowest types
on the left and a label-dependent length bound on the right. -/
def SingleBlock (D : Spectrum.{a,b} A.test) (C : D.Label → CompactModel.{u,v,r} A) : Prop :=
  ∀ i, ∃ b : ℝ, ∀ f : A.test, ∃ h : A.test,
    h.val ∈ typeSum A.left (L.lowest (C i)) ∧
    h.val ∈ typeSum A.right {τ | L.size τ ≤ b} ∧
    ∀ y, D.label y = i → D.transform h y = D.transform f y

end TypeLength

variable {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- One choice of parabolic and nonzero inducing representation. -/
structure InducingBlock (R : RealReductiveGroup 𝔸 G) where
  P : ParabolicPair R
  σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup
  nonzero : Nontrivial σ.Space

/-- Restriction of normalized induction at exponent `ν` to the maximal compact. -/
def InducingBlock.model [T2Space G] {R : RealReductiveGroup 𝔸 G}
    (M : InducingBlock R) {X : Type v} [TopologicalSpace X]
    {B : TwistedSpace G X} (hB : B.IsTopological) (δ : X) (ν : M.P.ComplexDual) :
    CompactModel (Tests.smooth R B hB δ) where
  space := (M.P.normalizedInduction M.σ ν).Space
  action := (M.P.normalizedInduction M.σ ν).toFrechet.linearRepresentation.comp
    R.maximalCompact.subtype

/-- Finite detection of inducing labels by compact types, and construction
of the order and interpolation data from a one-block lifting property. -/
def InducedTypesStatement : Prop :=
  ∀ {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [m : MeasurableSpace G] [h : BorelSpace G]
    (R : RealReductiveGroup 𝔸 G) {X : Type v} [TopologicalSpace X]
    (B : TwistedSpace G X) (hB : B.IsTopological) (δ : X)
    (μ : Measure G) [μ.IsMulLeftInvariant] (ω : G →* ℂ),
    let A := Tests.smooth R B hB δ
    ∀ (D : Spectrum.{a,b} A.test) (M : D.Label → InducingBlock.{u,w,p} R)
      (L : TypeLength A),
      let C := fun i => (M i).model hB δ 0
      L.Separates C →
      (∀ y, (fun f => D.transform f y) ∈ Submodule.span ℂ
        {f | ∃ ν, @IsTraceOf.{u,v,t,max u w} A m h δ μ ω ((M (D.label y)).model hB δ ν) f}) →
      (∀ τ : A.Types, {i | ∃ ν, Occurs (A := A) τ ((M i).model hB δ ν).action}.Finite) ∧
      (∀ Ω, ∃ s, ∀ f : A.test, f.val ∈ A.leftPart Ω → D.Supported s f) ∧
      (L.SingleBlock D C → ∃ o : PartialOrder D.Label, Nonempty (@Interpolation A D o))

end Langlands.Endoscopy.Archimedean.CompactTransfer
