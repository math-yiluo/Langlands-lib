import Langlands.Endoscopy.EllipticSL2.MixedProductFiniteConorm
import Langlands.Endoscopy.EllipticSL2.MixedProductLiftedComparison

/-! # Finite conorm comparisons with varying lifted presentations -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed.Lifts
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

variable {K : Type} [Field K] [NumberField K] {I J H X : Type*}
  {r : I ↪ RealPlace K} {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  (U : Finset K) (V : Finset (Scalars S))
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype H] [DecidableEq J]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) {π : H → J} {N : Choices d S}
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  {L : QuasiSplitChart K} {G : GroupScheme (Spec (CommRingCat.of K))}
  {τ : G ≅ G} {D : TwistedInnerForm τ L} {B : EllipticEndoscopy L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {m : B.Measures D ha} {f : X → Test G} {g : X → B.FunctionSpace D}
  {P : X × positiveTwistedCentre τ → Source I S →₀ ℂ}

section Descent
variable {Y Z : I → Type} {E : ∀ i, Presentation (radicands r d i) (Y i) (Z i)}
  (C : Lifts r W E z π) (O : Quotients N) (R : (I → groupTests) → globalSamples r S d W → ℂ)
  {Q : X × positiveTwistedCentre τ → LiftedTarget d Y S →₀ ℂ}

/-- Bound the traces after incorporating the real and finite lift weights.
Both regular coefficients and singular coefficients can differ between sides. -/
def Bounded (m : B.Measures D ha) (f : X → Test G) (g : X → B.FunctionSpace D)
    (P : X × positiveTwistedCentre τ → Source I S →₀ ℂ)
    (Q : X × positiveTwistedCentre τ → LiftedTarget d Y S →₀ ℂ)
    (s : Finset (X × positiveTwistedCentre τ)) : Prop :=
  ∀ (T : AdmissibleTriple D) (q : B.M.FPoints D), T.A.Links B D T.point q →
    ∀ M : B.OrbitalData D q, ∃ (b b' : Row d W →₀ ℂ), ∃ p c,
      TraceSupport U V (scaleRegularMass C.regularWeight b) p ∧
      TargetTraceSupport U V π (scaleRegularMass C.regularWeight b') (C.centralMass c) ∧
      ∀ x ∈ s, T.pair.orbital (translate x.2 (f x.1)) =
        Finsupp.linearCombination ℂ (C.sourceExpansion b O R hz A p) (P x) ∧
        M.orbital (shift B D (m.n x.2) (g x.1)) =
          Finsupp.linearCombination ℂ (C.targetExpansion b' c) (Q x)

omit [BorelSpace (SL(2, ℝ))] [∀ i, (μ i).IsHaarMeasure] in
theorem bounded_iff (hR : C.RealFormula R a t μ dt) (s : Finset (X × positiveTwistedCentre τ)) :
    C.Bounded U V hz A O R m f g P Q s ↔
      BoundedOn r U V hz A π N a t μ dt W m f g P (fun x => (Q x).mapDomain (down r E S)) s := by
  constructor
  · intro h T q link M
    obtain ⟨b, b', p, c, hb, hc, h₀⟩ := h T q link M
    refine ⟨_, _, p, _, hb, hc, fun x hx => ?_⟩
    rw [Finsupp.linearCombination_mapDomain]
    simpa only [C.sourceExpansion_eq b O R a t μ dt hR, C.targetExpansion_eq] using h₀ x hx
  · intro h T q link M
    obtain ⟨b, b', p, c, hb, hc, h₀⟩ := h T q link M
    obtain ⟨c', rfl⟩ := C.centralMass_surjective c
    refine ⟨scaleRegularMass C.regularWeight⁻¹ b, scaleRegularMass C.regularWeight⁻¹ b', p, c',
      ?_, ?_, fun x hx => ?_⟩
    · rwa [scaleRegularMass_inv]
    · rwa [scaleRegularMass_inv]
    · rw [C.sourceExpansion_eq _ O R a t μ dt hR, C.targetExpansion_eq,
        scaleRegularMass_inv, scaleRegularMass_inv]
      simpa only [Finsupp.linearCombination_mapDomain] using h₀ x hx

end Descent

variable {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i x h, CompatibleOrbits (μ i) (dt i) (ν i x h))
  {ρ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ}
  (hρ : ∀ i, (fun y => (ρ i y : ℂ)) ∈ smoothUnits (radicands r d i))
  (χ : ∀ i, (Extension (radicands r d i))ˣ →* ℂˣ)
  (θ : ∀ i, Torus (radicands r d i) →* ℂˣ) (s : I → ℝˣ)
  (hχ : ∀ i, IsChi (radicands r d i) (χ i))
  (hθ : ∀ i x, rootParameter (χ i) x * θ i (hilbertMap (radicands r d i) x) = 1)
  {Q : X × positiveTwistedCentre τ →
    LiftedTarget d (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ}

/-- The presentation, lifts and compatible finite quotient measures may be
chosen anew for each finite subfamily. -/
def EitherBounded (π : H → J) (N : Choices d S) (W : Set (Coordinates S))
    (m : B.Measures D ha) (f : X → Test G) (g : X → B.FunctionSpace D)
    (P : X × positiveTwistedCentre τ → Source I S →₀ ℂ)
    (Q : X × positiveTwistedCentre τ →
      LiftedTarget d (fun i => realGenuineTests (radicands r d i)) S →₀ ℂ)
    (F : Finset (X × positiveTwistedCentre τ)) : Prop :=
  (∃ (C : Lifts r W (genuine _) z π) (O : Quotients N),
    C.Bounded U V hz A O (C.genuineRow a t ν) m f g P Q F) ∨
  (∃ (C : Lifts r W (classicalTests hρ) z π) (O : Quotients N),
    C.Bounded U V hz A O (C.auxiliaryRow hρ a t ν χ θ s) m f g P (compared hρ Q) F)

include hu hν hχ hθ in
theorem EitherBounded.down {F : Finset (X × positiveTwistedCentre τ)}
    (h : EitherBounded U V hz A a t ν hρ χ θ s π N W m f g P Q F) :
    BoundedOn r U V hz A π N a t μ dt W m f g P
      (fun x => (Q x).mapDomain (Mixed.down r (genuine _) S)) F := by
  rcases h with ⟨C, O, h⟩ | ⟨C, O, h⟩
  · exact (C.bounded_iff U V hz A a t μ dt O _ (C.genuineFormula a t ν μ dt hu hν) F).mp h
  · have h' := (C.bounded_iff U V hz A a t μ dt O _
      (C.auxiliaryFormula hρ a t ν χ θ s hχ hθ μ dt hu hν) F).mp h
    simpa only [down_compared] using h'

variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
  (hb : ∀ F : Finset (X × positiveTwistedCentre τ),
    F.card ≤ U.card + Fintype.card J * (2 ^ Fintype.card I * V.card) + 1 →
    EitherBounded U V hz A a t ν hρ χ θ s π N W m f g P Q F)
  (he : ∀ x, (∃ (C : Lifts r W (genuine _) z π) (O : Quotients N),
    LiftedAgreement r (genuine _) O C.σ (C.genuineRow a t ν) C.τ (P x) (Q x)) ∨
    (∃ (C : Lifts r W (classicalTests hρ) z π) (O : Quotients N),
    LiftedAgreement r (classicalTests hρ) O C.σ (C.auxiliaryRow hρ a t ν χ θ s) C.τ
      (P x) (compared hρ Q x)))

include hu hν hχ hθ hW hb he in
theorem matchesTranslates_iff_selected {n : ℕ} {R : Fin n → X × positiveTwistedCentre τ}
    (hs : Samples r U V N a t μ dt hz A W P R) :
    (∀ i, MatchesTranslates m (f i) (g i)) ↔ MatchesSelected m f g R := by
  have he' (x) : RegularAgreement r N a t μ dt W (P x)
      ((Q x).mapDomain (Mixed.down r (genuine _) S)) := by
    rcases he x with ⟨C, O, h⟩ | ⟨C, O, h⟩
    · exact (liftedAgreement_iff r _ O _ _ _ a t _ μ dt C.hτ
        (C.genuineFormula a t ν μ dt hu hν) _).mp h
    · have h' := (liftedAgreement_iff r _ O _ _ _ a t _ μ dt C.hτ
        (C.auxiliaryFormula hρ a t ν χ θ s hχ hθ μ dt hu hν) _).mp h
      rwa [down_compared] at h'
  refine Samples.matchesTranslates_iff r U V hz A π N a t μ dt hW ?_ he' hs
  apply (boundedConorms_iff_finite r U V hz A π N a t μ dt hW he').mpr
  exact fun F hF => (hb F hF).down U V hz A a t μ dt ν hu hν hρ χ θ s hχ hθ

open scoped CategoryTheory.MonObj in
include hu hν hχ hθ hW hb he in
theorem averagedMatching_of_selected {n : ℕ} {R : Fin n → X × positiveTwistedCentre τ}
    (hs : Samples r U V N a t «μ» dt hz A W P R) (hr : MatchesSelected m f g R)
    (F : Inputs.{0}) {hG : IsConnectedReductive G} (hτ : IsQuasiSemisimple τ 1)
    (hreg : SplitRegular τ) (M : EllipticMeasures hG τ)
    (hf : ∀ i, IsTest hG (f i)) (hg : ∀ i, B.TestFunction D (g i)) :
    ∀ i, m.AveragedMatching M (g i) (f i) :=
  fun i => averaged F hτ hreg M m (hf i) (hg i)
    ((matchesTranslates_iff_selected U V hz A a t «μ» dt ν hu hν hρ χ θ s hχ hθ
      hW hb he hs).mpr hr i)

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed.Lifts
