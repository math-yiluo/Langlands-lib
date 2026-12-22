import Langlands.Endoscopy.Archimedean.CompactInterpolation
import Langlands.Endoscopy.Archimedean.CompactOrbits
import Langlands.Endoscopy.Archimedean.OmegaRepresentation
import Langlands.Representation.RealReductive.MaximalCompactProof

/-! # Occurrence of compact types in twisted traces -/

noncomputable section
open MeasureTheory Langlands.RealReductive Langlands.LinearLieGroup

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe u v w a b r

/-- The test space in twisted group charts with the Cartan maximal compact. -/
def Tests.smooth {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (R : RealReductiveGroup 𝔸 G) {X : Type v} [TopologicalSpace X]
    (B : TwistedSpace G X) (hB : B.IsTopological) (δ : X) : Tests.{u,v} where
  G := G
  X := X
  twist := B
  topological := hB
  K := R.maximalCompact
  compact := R.isMaximalCompact.1
  maximal H h hH := R.isMaximalCompact.2 H hH h
  test := OmegaRepresentation.tests R B
  continuous f hf := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    have h : Continuous (fun g => f (B.left g δ)) := (hf δ).1.continuous
    let e := B.chartHomeomorph hB δ
    have he : (fun g => f (B.left g δ)) ∘ e.symm = f :=
      funext fun x => congrArg f (e.apply_symm_apply x)
    exact he ▸ h.comp e.symm.continuous

variable {A : Tests.{u,v}} {ω : A.G →* ℂ}

/-- Restrict the ordinary Hilbert action to the maximal compact. -/
abbrev compactAction (π : OmegaRepresentation.{u,v,w} A.twist ω) :
    Representation ℂ A.K π.ordinary.Space :=
  π.ordinary.toFrechet.linearRepresentation.comp A.K.subtype

/-- A common compact model for the parameters belonging to a single inducing block. -/
structure CompactModel (A : Tests.{u,v}) where
  space : Type r
  [add : AddCommGroup space]
  [module : Module ℂ space]
  action : Representation ℂ A.K space

attribute [instance] CompactModel.add CompactModel.module

def Occurs {V : Type*} [AddCommGroup V] [Module ℂ V] (τ : A.Types)
    (ρ : Representation ℂ A.K V) : Prop :=
  ∃ i : τ.rep.IntertwiningMap ρ, Function.Injective i

/-- A character in the chart at `δ`, with an untwisted compact action
embedding in the given model. The height twist may be arbitrary. -/
def IsTraceOf [MeasurableSpace A.G] [BorelSpace A.G] (δ : A.X) (μ : Measure A.G)
    (ω : A.G →* ℂ) (C : CompactModel.{u,v,r} A) (t : A.test → ℂ) : Prop :=
  ∃ (π : OmegaRepresentation.{u,v,w} A.twist ω)
    (i : (compactAction (A := A) π).IntertwiningMap C.action), Function.Injective i ∧
    ∃ (n : ℕ) (H : Height A.twist n) (z : PW.Parameter n),
      ∀ f : A.test, (π.modify (H.twist ω z)).HasTrace δ μ f.val (t f)

/-- Detection of compact types by an integrated twisted character, and a
uniform spectral bound for spans of such characters with finite occurrence. -/
def TraceOccurrenceStatement : Prop :=
  ∀ (A : Tests.{u,v}) [MeasurableSpace A.G] [BorelSpace A.G] (δ : A.X)
    (μ : Measure A.G) [μ.IsMulLeftInvariant] (ω : A.G →* ℂ),
    (∀ (n : ℕ) (H : Height A.twist n) (k : A.K), H.group k.val = 0) ∧
    (∀ (π : OmegaRepresentation.{u,v,w} A.twist ω) (Ω : Set A.Types)
      (f : A.test) (c : ℂ), f.val ∈ typeSum A.left Ω → π.HasTrace δ μ f.val c →
      c ≠ 0 → ∃ τ ∈ Ω, Occurs (A := A) τ (compactAction (A := A) π)) ∧
    (∀ (D : Spectrum.{a,b} A.test) (C : D.Label → CompactModel.{u,v,r} A),
      (∀ y, (fun f => D.transform f y) ∈
        Submodule.span ℂ {t | IsTraceOf.{u,v,w,r} δ μ ω (C (D.label y)) t}) →
      (∀ τ : A.Types, {l | Occurs (A := A) τ (C l).action}.Finite) →
      ∃ occurs : A.Types → Finset D.Label,
        (∀ τ l, l ∈ occurs τ ↔ Occurs (A := A) τ (C l).action) ∧
        (∀ Ω (f : A.test), f.val ∈ A.leftPart Ω → ∀ y, D.transform f y ≠ 0 →
          ∃ τ ∈ Ω, D.label y ∈ occurs τ) ∧
        ∀ Ω, ∃ s, ∀ f : A.test, f.val ∈ A.leftPart Ω → D.Supported s f)

end Langlands.Endoscopy.Archimedean.CompactTransfer
