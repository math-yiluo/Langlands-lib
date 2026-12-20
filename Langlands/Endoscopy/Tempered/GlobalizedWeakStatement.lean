import Langlands.Endoscopy.Tempered.TransportedActionStatement
import Langlands.Endoscopy.Tempered.StandardRowStatement
import Langlands.Endoscopy.Tempered.WeakGlobalization
import Langlands.Endoscopy.Tempered.RealLeviExpansionStatement

/-! # Weak comparison for a globalized standard image -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous WeakGlobalization NumberField Real.RestrictedTrace MeasureTheory HarmonicAnalysis

universe u v w i g r o a j y t l q x c G V f h s b W Y k R d m n I S L J U K B O α β γ δ ε η

namespace TablePlace
variable (P : TablePlace.{u,v,w,i,g,r,o,a}) {X : Type x} {N : Lifts.{x,c} X}
  {F : Type f} (D : Place.{x,c,G,V,f,h} N F) (k : X) (φ : SchwartzBruhat P.H → F)

/-- Realization on the induced occurrences with the prescribed measures and
outer projection, before comparing traces. -/
def SourceAt : Prop :=
  ∃ e : D.space.G ≃ₜ* P.H, Measure.map e D.space.μ = P.haar ∧
    P.OnOccurrences e (localModel D k) ∧ ∀ f y, D.space.eval (φ f) y = outerAverage P.c f (e y)

/-- Matching transport and evaluation on ordered pure tensors. -/
def TargetAt : Prop :=
  ∃ ψ : P.pair.Tests → (D.target k).Y,
    (∀ h, (D.target k).value (ψ h) =
      P.B.S.connectedValue P.pair.split.pos.param P.pair.posPacket h.1 *
      P.B.S.connectedValue P.pair.split.neg.param P.pair.negPacket h.2) ∧
    ∀ f h, P.pair.Matches (P.extend f) h → (D.target k).Matches (φ f) (ψ h)

end TablePlace

/-- Conditional on transfer and the restricted summed comparison, isolate the
component of the standard row and obtain a single nonzero scalar on both models. -/
def GlobalizedWeakStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}), P.B.Presents P.x →
    (P.R.lift P.p P.z.toWeyl).rep ∈ P.H → P.LocalDetection.{u,v,w,i,g,r,o,a,j,y,t,l,q} →
  ∀ {ι : Type I} [Fintype ι] (L₀ : LocalData ι P.x.G.Weil) (R₀ : P.StandardRow L₀)
    (P₀ : Setting.{K,B}) [CompactSpace (Global.AdeleQuotient P₀.E)]
    (A₀ : L₀.Simple P₀.C) (Hf : WeakGlobalization.Places.{I,K,B,u,O} P₀ A₀) (T₀ : Infinity P₀ A₀),
    P₀.seed = A₀.param → T₀.spectrum.ImageRules →
    (∀ p, P₀.InFamily p → Finite (Subgroup.center (P₀.centralizer p)) →
      Nonempty (T₀.spectrum.Coordinates p)) →
  ∀ (A : L₀.signs.Presentation.{I,x}) (M : L₀.signs.residual.Presentation.{I,S})
    (Q : L₀.signs.Presentation.{I,U})
    (cse : Regime) [Fintype (Signs.X A cse)],
    L₀.signs.Pattern cse → (L₀.signs.special = true → P.p.component P.z ∈ (P.B.P P.x).family.plus) →
    (cse = .regular → P.Reflects) →
  ∀ {N : Lifts.{x,c} (Signs.X A cse)} {F : Type f}
    (D : Family.{x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} N F)
    (C : Signs.Coordinates A Q cse D.distinguished.loc), D.Inputs →
    (A₀.Assembled → Hf.FiniteTests → Spectrum.Tests (P := P₀) → D.comparison.Summed) →
  ∀ (Treal : T₀.Packets.{I,K,B,u,S,L,J} M) (τ : D.A ≃ InfinitePlace P₀.K)
    (Rreal : ∀ v, RealInduction.{I,S,L,J,α,β,γ,δ,ε,η} (Treal.packet (τ v)))
    (ψ : ∀ v, (Rreal v).D.allowed → D.archTest v),
    (∀ J₀ : L₀.signs.Classes (P.B.P P.x).family,
      (∀ j, R₀.block (J₀.tag ((P.B.P P.x).family.classOf j)) = (P.B.P P.x).block j) →
      ∀ i : Signs.X A cse,
        let loc := D.distinguished.loc
        Signs.AtPacket Q J₀ (C.read (loc.fromN (loc.normalizer (N.u i)))) (P.p.component P.z) →
        Signs.AtPacket Q J₀ (C.read (loc.fromS (loc.semisimple (N.s i)))) (P.p.component P.z) →
        (∃ φ, P.SourceAt D.distinguished i φ ∧ P.TargetAt D.distinguished i φ) ∧
        (∀ v, ∃ Q' : TablePlace.{u,v,w,i,g,r,o,a},
          Q'.LocalDetection.{u,v,w,i,g,r,o,a,j,y,t,l,q} ∧ (∃ φ, Q'.SourceAt (D.aux v) i φ)) ∧
        ∀ (j₀ : M.S →ₗ[Bit] A.S), Signs.FromLevi A M j₀ → Function.Injective j₀ →
          ∀ e : Signs.X A cse ≃ M.S, e i = 0 → (∀ y, j₀ (e y) = y.val - i.val) →
            ∀ v, Nonempty ((Rreal v).Localizes e.toEmbedding (D.arch v) (ψ v))) →
    ∃ (J₀ : L₀.signs.Classes (P.B.P P.x).family) (a₀ : L₀.signs.raw) (i : Signs.X A cse),
      (∀ j, R₀.block (J₀.tag ((P.B.P P.x).family.classOf j)) = (P.B.P P.x).block j) ∧
      (∀ c, (P.B.P P.x).family.collapse (P.p.component P.z) c = a₀.val (J₀.tag c)) ∧
      C.read (D.distinguished.loc.component (N.component i)) = Q.project a₀ ∧
      P.WeakWith (D.distinguished.pair i)

end Langlands.Endoscopy.Tempered
