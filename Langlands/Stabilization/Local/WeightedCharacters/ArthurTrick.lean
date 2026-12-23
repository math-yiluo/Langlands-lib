import Langlands.Stabilization.Local.WeightedCharacters.GeometricStabilization
import Langlands.Stabilization.Local.WeightedCharacters.RelevantDescent
import Langlands.Stabilization.Local.WeightedCharacters.NonrelevantDescent
import Mathlib.Topology.NhdsSet

/-! # Arthur's argument for unitary central character -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Filter Classical Finset
open scoped _root_.Topology

universe u v w k r i a b c d e y x p q

/-- Trace and descent data for the generators
in the Grothendieck decomposition of X.4.5(ii). -/
inductive ArthurTerm (W : Type k) [Group W] [TopologicalSpace W] where
  | diagonal (H : LocalComparison.{u,v,w,k,r,i} W) (hm : H.m = ⊤)
      (τ : (H.R.SB H.base).Q →ₗ[ℂ] ℂ)
      (trace : H.R.SI H.base = τ.comp (H.R.ordinary.proj H.base))
  | tempered (H : LocalComparison.{u,v,w,k,r,i} W) (hm : ⊤ ≠ H.m)
      (τ : (H.R.SB H.base).Q →ₗ[ℂ] ℂ)
      (η : ∀ l, CompactSystem.Row H.R.A (H.R.B l).Q)
      (recη : ∀ l, H.R.maps.compact.Recursion (H.R.maps.phi l) (η l))
      (trace : ∀ g, H.R.J g = ((τ.comp (H.R.ordinary.proj H.base)).comp
        (H.R.maps.ordinary.cφ H.base g)))
      (above : Set H.Ω) (proper : H.base ∉ above)
      (top : ∀ t, H.C.mid ⊤ t ∈ above)
      (child : ∀ h ∈ above, ∀ s, H.R.ordinary.child h s ∈ above)
  | relevant {Z : Type} [CommGroup Z]
      {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {Λ : Type w} [Fintype Λ] (P : RelevantCentres W Z E Λ) (hc : P.Compatible)
      (proper : P.aM ⊓ P.aGᗮ ≠ P.aR ⊓ P.aGᗮ)
      {Ω : Type i} [PartialOrder Ω] [Fintype Ω] {R : Spectrum.{u,v,k,r,i} W Ω}
      (C : RelevantTests P R) {Y : Type y} [MeasurableSpace Y] (μ : Measure Y)
      (J : Y → ∀ h, (R.B h).Test →ₗ[ℂ] ℂ) (f : C.source.Q)
      (descent : C.StableDescent μ J f)
      (constant : ∀ l s, P.occurs l s → C.restrict l s (C.upperInput f s) =
        C.lowerInput f l (P.project l s).2)
      (integrable : ∀ l, ∀ t ∈ P.lower l, Integrable (C.lowerValue J f l t) μ)
      (F : Λ → LeviComparisons.{u,v,w,k,r,i,a,b,c,d} W) (j : ∀ l, Y → (F l).I)
      (identify : ∀ l y, C.inducing J f l y = ((F l).term (j l y)).endoscopic ⊤)
      (geometry : ∀ l, P.aL l ⊓ P.aGᗮ ≠ ⊥ → (F l).Stabilized)
  | nonrelevant {T : Type} [CommGroup T]
      {Ω : Type i} [PartialOrder Ω] [Fintype Ω] {R : Spectrum.{u,v,k,r,i} W Ω}
      (P : NonrelevantTests T R) (f : P.source.Q)
      {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {ι : Type w} (s : Finset ι) (B : ι → EllipticBlock.{u,v,k,r,i,e,y} P E)
      (compat : ∀ a ∈ s, (B a).Compatible.{u,v,k,r,i,e,y,x} f)
      (expand : ∀ t ∈ P.upper, P.upperValue f t = ∑ a ∈ s, (B a).term f t)

namespace ArthurTerm

variable {W : Type k} [Group W] [TopologicalSpace W]

/-- Transferred trace, ordinary tempered recursion, ordinary descent, or
the zero transfer of induction from a nonrelevant Levi. -/
def ordinary (T : ArthurTerm.{u,v,w,k,r,i,a,b,c,d,e,y,x} W) : ℂ := by
  cases T with
  | diagonal H _ τ _ => exact τ (H.transfer (H.x H.m))
  | tempered H _ τ _ _ _ _ _ _ _ =>
      exact H.D.invariant (fun g => (τ.comp H.transfer).comp
        (H.D.ordinary.cφ H.m g)) ⊤ (H.x ⊤)
  | relevant P _ _ _ μ _ _ _ _ _ F j _ _ =>
      exact ∑ l, (P.d l : ℂ) * ∫ y, ((F l).term (j l y)).ordinary ⊤ ∂μ
  | nonrelevant => exact 0

/-- The invariant endoscopic sum before descent. -/
def endoscopic (T : ArthurTerm.{u,v,w,k,r,i,a,b,c,d,e,y,x} W) : ℂ := by
  cases T with
  | diagonal H _ _ _ => exact H.C.invariantE H.m (H.x H.m)
  | tempered H _ _ _ _ _ _ _ _ _ => exact H.C.invariantE ⊤ (H.x ⊤)
  | relevant _ _ _ C _ _ f _ _ _ _ _ _ _ => exact C.induced f
  | nonrelevant P f _ _ _ _ => exact P.induced f

end ArthurTerm

/-- The imaginary axis in coordinates on the complexified spectral space. -/
def imaginaryAxis (σ : Type p) : Set (σ → ℂ) := {z | ∀ j, (z j).re = 0}

/-- A fixed central character and a class in the complexified Grothendieck
space. Both weighted evaluations vary linearly on this space. -/
structure ArthurFamily (W : Type k) [Group W] [TopologicalSpace W] where
  Z : Type
  [group : CommGroup Z]
  χ : Z →* ℂˣ
  σ : Type p
  [finite : Fintype σ]
  regular : Set (σ → ℂ)
  V : Type q
  [add : AddCommGroup V]
  [module : Module ℂ V]
  π : V
  ordinary : (σ → ℂ) → V →ₗ[ℂ] ℂ
  endoscopic : (σ → ℂ) → V →ₗ[ℂ] ℂ
  H : (σ → ℂ) → LocalComparison.{u,v,w,k,r,i} W
  J : ∀ z, ∀ g, ((H z).B g).Test →ₗ[ℂ] ℂ
  original : ∀ z, ordinary z π = (H z).D.invariant (J z) ⊤ ((H z).x ⊤)
  transferred : ∀ z, endoscopic z π = (H z).C.invariantE ⊤ ((H z).x ⊤)
  generators : Set V
  decompose : (∀ t, ‖(χ t : ℂ)‖ = 1) → π ∈ Submodule.span ℂ generators
  domain : V → Set (σ → ℂ)
  near : ∀ v ∈ generators, domain v ∈ 𝓝ˢ (imaginaryAxis σ)
  term : ∀ v ∈ generators, ∀ z ∈ domain v ∩ regular,
    ArthurTerm.{u,v,w,k,r,i,a,b,c,d,e,y,x} W
  ordinaryValue : ∀ v hv z hz, ordinary z v = (term v hv z hz).ordinary
  endoscopicValue : ∀ v hv z hz, endoscopic z v = (term v hv z hz).endoscopic

attribute [instance] ArthurFamily.group ArthurFamily.finite ArthurFamily.add ArthurFamily.module

variable {W : Type k} [Group W] [TopologicalSpace W]
  (A : ArthurFamily.{u,v,w,k,r,i,a,b,c,d,e,y,x,p,q} W)

/-- Local constancy of both distributions for a unitary representation. -/
def ArthurFamily.LocallyConstantAtAxis : Prop :=
  ∀ z ∈ imaginaryAxis A.σ, ∀ᶠ t in 𝓝 z,
    A.ordinary t A.π = A.ordinary z A.π ∧ A.endoscopic t A.π = A.endoscopic z A.π

def ArthurFamily.Matches (z : A.σ → ℂ) : Prop :=
  (A.H z).C.invariantE ⊤ ((A.H z).x ⊤) = (A.H z).D.invariant (A.J z) ⊤ ((A.H z).x ⊤)

/-- MW X.4.5(ii), pp. 1195–1196 and the following remark. Only proper
ambient geometric hypotheses enter the relevant induction case. -/
def ArthurTrickStatement : Prop :=
  ∀ {W : Type k} [Group W] [TopologicalSpace W],
    (∀ T : ArthurTerm.{u,v,w,k,r,i,a,b,c,d,e,y,x} W, T.endoscopic = T.ordinary) ∧
    ∀ A : ArthurFamily.{u,v,w,k,r,i,a,b,c,d,e,y,x,p,q} W, (∀ t, ‖(A.χ t : ℂ)‖ = 1) →
      (∃ U : Set (A.σ → ℂ), IsOpen U ∧ imaginaryAxis A.σ ⊆ U ∧
        ∀ z ∈ U, z ∈ A.regular → A.Matches z) ∧
      (imaginaryAxis A.σ ⊆ closure A.regular → A.LocallyConstantAtAxis →
        ∀ z ∈ imaginaryAxis A.σ, A.Matches z)

end Langlands.Stabilization.Local.WeightedCharacters
