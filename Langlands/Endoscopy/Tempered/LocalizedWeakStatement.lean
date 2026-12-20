import Langlands.Endoscopy.Tempered.TwoCosetDetectionStatement
import Langlands.Endoscopy.Tempered.TableTraceStatement
import Langlands.Endoscopy.Tempered.SimultaneousTestsStatement
import Langlands.Endoscopy.Tempered.PacketSignsStatement
import Langlands.Endoscopy.Tempered.WeakComponents
import Langlands.Endoscopy.Tempered.WeakLeviTests

/-! # Weak comparison on a distinguished component of a restricted sum -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Simultaneous WeakGlobalization Langlands.Endoscopy.Classification HarmonicAnalysis
universe u v w i g r o a j y t l q x c G V f h s b W Y k R d m n I S L J Z p z U M H

namespace TablePlace
variable (P : TablePlace.{u,v,w,i,g,r,o,a})

/-- Either resolution may be used at each place independently. -/
def LocalDetection : Prop :=
  Nonempty P.Detection.{u,v,w,i,g,r,o,a,j,y,t,l,q} ∨ Nonempty P.TwoCoset.{u,v,w,i,g,r,o,a,l,q}

private abbrev carrierOf {K : Type g} [Group K] {A : Type r} [AddCommGroup A] [Module ℂ A]
    (_ : Representation ℂ K A) := A

abbrev occurrenceSpace (b : P.residualOcc) :=
  carrierOf (P.R.ind P.p ((P.B.packet P.p.residual).toSupport b))

variable {X : Type x} {N : Lifts.{x,c} X} {F : Type f}
    (D : Place.{x,c,G,V,f,h} N F) (k : X)

abbrev localModel := D.operator (D.loc.normalizer (N.u k))

/-- Block identities on the actual carrier of the localized operator. -/
def BlocksAt (φ : SchwartzBruhat P.H → F) : Prop :=
  ∃ (inc : ∀ b, P.occurrenceSpace b →ₗ[ℂ] (localModel D k).V)
    (proj : ∀ b, (localModel D k).V →ₗ[ℂ] P.occurrenceSpace b),
  (∑ b, inc b ∘ₗ proj b = LinearMap.id) ∧
  (∀ b y, proj b ((localModel D k).R (inc b y)) =
    (↑(P.B.C.kind (P.B.P P.x).group).index : ℂ)⁻¹ • occurrenceMap P.R P.p P.z b y) ∧
  ∀ b f y, (localModel D k).action (φ f) (inc b y) = inc b
    (let d := (P.B.packet P.p.residual).toSupport b
     (Character.finiteRankIntegratedAction (P.B.group P.x).haar (P.R.ind P.p d)
       (P.R.adm P.p d) (P.extend (outerAverage P.c f))).val y)

/-- Matching and ordered endoscopic factors for the same source map. -/
def MatchedAt : Prop :=
  ∃ (φ : SchwartzBruhat P.H → F) (ψ : P.pair.Tests → (D.target k).Y)
    (pos : P.B.S.ConnectedTest P.pair.split.pos.param.group → ℂ)
    (neg : P.B.S.ConnectedTest P.pair.split.neg.param.group → ℂ),
  P.BlocksAt D k φ ∧
  Nonempty (FactorModel.{u,v,w,i,g,r,o,p} P.B P.pair.split.pos.param P.pair.posPacket pos) ∧
  Nonempty (FactorModel.{u,v,w,i,g,r,o,z} P.B P.pair.split.neg.param P.pair.negPacket neg) ∧
  (∀ h, (D.target k).value (ψ h) = pos h.1 * neg h.2) ∧
  ∀ f h, P.pair.Matches (P.extend f) h → (D.target k).Matches (φ f) (ψ h)

/-- The same scalar on the local pair and on supported tests of the packet table. -/
def WeakWith (D : LocalPair.{f,h} F) : Prop :=
  ∃ e : ℂ, e ≠ 0 ∧ (∀ f h, D.matchesTest f h → D.stable h = e * D.op f) ∧
    let s := P.p.component P.z + (P.B.P P.x).sArthur
    ∀ f, P.B.S.Support (P.B.P P.x) s f → ∀ h, (P.D.E P.x s).Matches f h →
      (P.D.E P.x s).value h = e * P.R.value P.p P.z f

end TablePlace

namespace WeakGlobalization.Signs
variable {ι : Type I} [Fintype ι] {B : Signs ι} (A : B.Presentation.{I,x})
    (Q : B.Presentation.{I,U}) (cse : Regime) {N : Lifts.{x,c} (X A cse)}

/-- The actual component maps read the determinant vector compatibly at the
prescribed place, on the full group before the summation range restriction. -/
structure Coordinates (D : Localization N) where
  glob : A.S ↪ N.C
  read : D.C ↪ Q.S
  index : ∀ i, N.component i = glob i.val
  localize : ∀ a, read (D.component (glob (A.project a))) = Q.project a

/-- The fiber of the localized component corresponds exactly to the given
packet class, as tested on occurrences reading each raw sign vector. -/
def AtPacket {ι' : Type i} [Fintype ι'] {F : Packet.GoodFamily ι'} (C : B.Classes F)
    (t : Q.S) (x : Packet.A ι') : Prop :=
  ∀ (a : B.raw) (y : Packet.A ι'), (∀ c, F.collapse y c = a.val (C.tag c)) →
    (Q.project a = t ↔ F.centralRelations.mkQ y = F.centralRelations.mkQ x)

end WeakGlobalization.Signs

/-- At a prescribed local component, obtain one scalar for all supported
matching tests, before normalization on the generic member. -/
def LocalizedWeakStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}), P.B.Presents P.x → P.x.G.Tempered P.x.ψ →
    (P.R.lift P.p P.z.toWeyl).rep ∈ P.H →
    P.LocalDetection.{u,v,w,i,g,r,o,a,j,y,t,l,q} →
    ∀ {ι : Type I} [Fintype ι] {B : Signs ι} (A : B.Presentation.{I,x})
      (M₀ : B.residual.Presentation.{I,S}) (Q : B.Presentation.{I,U})
      (H₀ : B.residual.Presentation.{I,H}) (cse : Regime) [Fintype (Signs.X A cse)],
      Signs.Comparison A M₀ Q H₀ cse →
      (P.B.C.kind (P.B.P P.x).group = .evenO → B.special = true) →
      ∀ (J₀ : B.Classes (P.B.P P.x).family) (a₀ : B.raw),
        Signs.InSum Q cse (Q.project a₀) →
        (∀ c, (P.B.P P.x).family.collapse (P.p.component P.z) c = a₀.val (J₀.tag c)) →
      ∀ {N : Lifts.{x,c} (Signs.X A cse)} {F : Type f}
        (D : Family.{x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} N F)
        (C : Signs.Coordinates A Q cse D.distinguished.loc), D.Inputs → D.comparison.Summed →
      ∀ (π : D.A → Signs.RealPacket.{I,S,L,J} M₀), Signs.Covers π →
      ∀ (T : Signs.TraceData.{I,S,b,L,J,Z} π) [∀ v, Nonempty (T.Y v)]
        (ψ : ∀ v, T.Y v → D.archTest v), (∀ v, LinearIndependent ℂ (T.trace v)) →
      (∀ i : Signs.X A cse,
        let loc := D.distinguished.loc
        Signs.AtPacket Q J₀ (C.read (loc.fromN (loc.normalizer (N.u i)))) (P.p.component P.z) →
        Signs.AtPacket Q J₀ (C.read (loc.fromS (loc.semisimple (N.s i)))) (P.p.component P.z) →
        (P.MatchedAt.{u,v,w,i,g,r,o,a,x,c,G,V,f,h,p,z} D.distinguished i) ∧
        (∀ v, ∃ Q' : TablePlace.{u,v,w,i,g,r,o,a},
          Q'.LocalDetection.{u,v,w,i,g,r,o,a,j,y,t,l,q} ∧ (∃ φ, Q'.BlocksAt (D.aux v) i φ)) ∧
        ∀ (j₀ : M₀.S →ₗ[Bit] A.S), Signs.FromLevi A M₀ j₀ → Function.Injective j₀ →
          ∀ e : Signs.X A cse ≃ M₀.S, e i = 0 → (∀ y, j₀ (e y) = y.val - i.val) →
            T.Expands e.toEmbedding (fun v b t => ((D.arch v).block b (ψ v t)).matrix.trace)) →
      ∃ i : Signs.X A cse,
        C.read (D.distinguished.loc.component (N.component i)) = Q.project a₀ ∧
        P.WeakWith (D.distinguished.pair i)

end Langlands.Endoscopy.Tempered
