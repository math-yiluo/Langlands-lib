import Langlands.Endoscopy.EllipticSL2.MixedProductReferences
import Langlands.Endoscopy.EllipticSL2.MixedProductConorm

/-! # Finitely many translates determine a bounded family of conorm comparisons -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

variable {K : Type} [Field K] [NumberField K] {I J H X : Type*}
  (r : I ↪ RealPlace K) {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  (U : Finset K) (V : Finset (Scalars S))
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype H] [DecidableEq J]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (π : H → J) (N : Choices d S)
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  {L : QuasiSplitChart K} {G : GroupScheme (Spec (CommRingCat.of K))}
  {τ : G ≅ G} {D : TwistedInnerForm τ L} {B : EllipticEndoscopy L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {m : B.Measures D ha} {f : X → Test G} {g : X → B.FunctionSpace D}
  {P : X × positiveTwistedCentre τ → Source I S →₀ ℂ}
  {Q : X × positiveTwistedCentre τ → Target r d S →₀ ℂ}

/-- The masses can depend on the linked orbital data but are uniform over the
fixed family and all corresponding translates. The two sides have independent masses. -/
def BoundedConorms (W : Set (Coordinates S)) (m : B.Measures D ha)
    (f : X → Test G) (g : X → B.FunctionSpace D)
    (P : X × positiveTwistedCentre τ → Source I S →₀ ℂ)
    (Q : X × positiveTwistedCentre τ → Target r d S →₀ ℂ) : Prop :=
  ∀ (T : AdmissibleTriple D) (q : B.M.FPoints D), T.A.Links B D T.point q →
    ∀ O : B.OrbitalData D q, ∃ (b b' : Row d W →₀ ℂ), ∃ p c,
      TraceSupport U V b p ∧ TargetTraceSupport U V π b' c ∧
      (∀ x, T.pair.orbital (translate x.2 (f x.1)) =
        Finsupp.linearCombination ℂ (orbitalExpansion r b N a t μ dt hz A p) (P x)) ∧
      (∀ x, O.orbital (shift B D (m.n x.2) (g x.1)) =
        Finsupp.linearCombination ℂ (expansion r π c b' z) (Q x))

/-- A list of indices records both the member of the family and its central translate. -/
def MatchesSelected {n : ℕ} (m : B.Measures D ha) (f : X → Test G) (g : X → B.FunctionSpace D)
    (R : Fin n → X × positiveTwistedCentre τ) : Prop :=
  ∀ i, MatchesAtConorms B D (translate (R i).2 (f (R i).1))
    (shift B D (m.n (R i).2) (g (R i).1))

variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
  (h : BoundedConorms r U V hz A π N a t μ dt W m f g P Q)
  (he : ∀ x, RegularAgreement r N a t μ dt W (P x) (Q x))
  {n : ℕ} {R : Fin n → X × positiveTwistedCentre τ}

include hW h he in
theorem Samples.matchesTranslates_iff (hs : Samples r U V N a t μ dt hz A W P R) :
    (∀ i, MatchesTranslates m (f i) (g i)) ↔ MatchesSelected m f g R := by
  refine ⟨fun hm i => hm (R i).1 (R i).2, ?_⟩
  intro hr i l T q link O
  obtain ⟨b, b', p, c, hb, hc, hf, hg⟩ := h T q link O
  rw [hf (i, l), hg (i, l)]
  symm
  refine (Samples.compare_iff r U V N a t μ dt hz A π hW hs he hb hc).mpr ?_ (i, l)
  intro j
  rw [← hf (R j), ← hg (R j)]
  exact (hr j T q link O).symm

include hW h he in
theorem BoundedConorms.exists_selection :
    ∃ n ≤ U.card + Fintype.card J * (2 ^ Fintype.card I * V.card),
      ∃ R : Fin n → X × positiveTwistedCentre τ, Samples r U V N a t μ dt hz A W P R ∧
        ((∀ i, MatchesTranslates m (f i) (g i)) ↔ MatchesSelected m f g R) := by
  obtain ⟨n, hn, R, hs⟩ := exists_references r U V N a t μ dt hz A W P
  exact ⟨n, hn, R, hs, Samples.matchesTranslates_iff r U V hz A π N a t μ dt hW h he hs⟩

open scoped CategoryTheory.MonObj in
include hW h he in
theorem Samples.averagedMatching (hs : Samples r U V N a t «μ» dt hz A W P R)
    (hr : MatchesSelected m f g R) (F : Inputs.{0}) {hG : IsConnectedReductive G}
    (hτ : IsQuasiSemisimple τ 1) (hreg : SplitRegular τ) (M : EllipticMeasures hG τ)
    (hf : ∀ i, IsTest hG (f i)) (hg : ∀ i, B.TestFunction D (g i)) :
    ∀ i, m.AveragedMatching M (g i) (f i) :=
  fun i => averaged F hτ hreg M m (hf i) (hg i)
    ((Samples.matchesTranslates_iff r U V hz A π N a t «μ» dt hW h he hs).mpr hr i)

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
