import Langlands.Endoscopy.EllipticSL2.MixedProductLiftedExpansion
import Langlands.Endoscopy.EllipticSL2.MixedProductDetection

/-! # Conorms from lifted products calibrated on trace fibres -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed.Lifts
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  {r : I ↪ RealPlace K} {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H]
  [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  {Y V : I → Type} {E : ∀ i, Presentation (radicands r d i) (Y i) (V i)}
  {z : J → Points (radicands r d)} {π : H → J} (C : Lifts r W E z π)
  {N : Choices d S} (O : Quotients N) (R : (I → groupTests) → globalSamples r S d W → ℂ)
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i))) (hR : C.RealFormula R a t μ dt)
  (hz : ∀ j i, (z j i).val.val.im = 0) (A : Measures hz)

/-- Compare regular masses only after multiplying by the local weights and
adding over the global half-trace. Compare singular coefficients on finite trace fibres. -/
def Calibrated (b b' : Row d W →₀ ℂ) (p : J → (I → Bool) → LocalRow d W →₀ ℂ)
    (c : H → LocalRow d W →₀ ℂ) : Prop :=
  (scaleRegularMass C.regularWeight b).mapDomain halfTrace =
    (scaleRegularMass C.regularWeight b').mapDomain halfTrace ∧
  TraceCalibration r a t μ dt hz A π (C.centralMass c) p

include hR in
theorem calibrated_iff [Nonempty I] [∀ i, (dt i).IsHaarMeasure] (hinj : Function.Injective z)
    (b b' : Row d W →₀ ℂ) (p : J → (I → Bool) → LocalRow d W →₀ ℂ)
    (c : H → LocalRow d W →₀ ℂ) :
    C.Calibrated a t μ dt hz A b b' p c ↔
      C.sourceExpansion b O R hz A p = C.targetExpansion b' c ∘
        (down r E S).symm ∘ transferPair r N a t μ dt := by
  rw [Calibrated, C.sourceExpansion_eq b O R a t μ dt hR, C.targetExpansion_eq,
    ← orbitalExpansion_eq_transfer_iff r N a t μ dt hz A hinj π (C.centralMass c)]
  apply iff_of_eq
  apply congrArg (_ = ·)
  funext x
  simp only [Function.comp_apply, Equiv.apply_symm_apply]

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

variable {L : QuasiSplitChart K} {G : GroupScheme (Spec (CommRingCat.of K))}
  {τ : G ≅ G} {D : TwistedInnerForm τ L} {B : EllipticEndoscopy L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {m : B.Measures D ha} {f : Test G} {g : B.FunctionSpace D}
  {P : positiveTwistedCentre τ → Source I S →₀ ℂ}
  {Q : positiveTwistedCentre τ → LiftedTarget d Y S →₀ ℂ}

/-- A single set of masses for each linked pair and orbital datum, valid
on the entire family of corresponding translates of the fixed tests. -/
def Decomposes (m : B.Measures D ha) (f : Test G) (g : B.FunctionSpace D)
    (P : positiveTwistedCentre τ → Source I S →₀ ℂ)
    (Q : positiveTwistedCentre τ → LiftedTarget d Y S →₀ ℂ) : Prop :=
  ∀ (U : AdmissibleTriple D) (q : B.M.FPoints D), U.A.Links B D U.point q →
    ∀ T : B.OrbitalData D q, ∃ (b b' : Row d W →₀ ℂ), ∃ p c,
      C.Calibrated a t μ dt hz A b b' p c ∧
      (∀ l, U.pair.orbital (translate l f) =
        Finsupp.linearCombination ℂ (C.sourceExpansion b O R hz A p) (P l)) ∧
      (∀ l, T.orbital (shift B D (m.n l) g) =
        Finsupp.linearCombination ℂ (C.targetExpansion b' c) (Q l))

include hR in
theorem decomposes_iff :
    C.Decomposes O R a t μ dt hz A m f g P Q ↔
      Conorms r hz A π N a t μ dt W m f g P (fun l => (Q l).mapDomain (down r E S)) := by
  constructor
  · intro h U q link T
    obtain ⟨b, b', p, c, ⟨hb, p₀, hp, he⟩, hf, hg⟩ := h U q link T
    refine ⟨scaleRegularMass C.regularWeight b', p₀, C.centralMass c, hp, fun l => ?_, fun l => ?_⟩
    · rw [hf, C.sourceExpansion_eq b O R a t μ dt hR,
        orbitalExpansion_eq_of_trace r N a t μ dt hz A hb he]
    · rw [hg, C.targetExpansion_eq, Finsupp.linearCombination_mapDomain]
  · intro h U q link T
    obtain ⟨b, p, c, hp, hf, hg⟩ := h U q link T
    obtain ⟨c', rfl⟩ := C.centralMass_surjective c
    let b' := scaleRegularMass C.regularWeight⁻¹ b
    have hb : scaleRegularMass C.regularWeight b' = b := scaleRegularMass_inv _ _
    refine ⟨b', b', p, c', ⟨rfl, p, hp, fun _ _ => rfl⟩, fun l => ?_, fun l => ?_⟩
    · rw [hf, C.sourceExpansion_eq b' O R a t μ dt hR, hb]
    · rw [hg, C.targetExpansion_eq, Finsupp.linearCombination_mapDomain, hb]

variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
  (h : C.Decomposes O R a t μ dt hz A m f g P Q)
  (he : ∀ l, LiftedAgreement r E O C.σ R C.τ (P l) (Q l))

include hR hW h he in
theorem matchesTranslates : MatchesTranslates m f g := by
  apply Conorms.matchesTranslates r hz A π N a t μ dt hW
    ((C.decomposes_iff O R a t μ dt hR hz A).mp h)
  intro l
  exact (liftedAgreement_iff r E O C.σ R C.τ a t (P l) μ dt C.hτ hR (Q l)).mp (he l)

open scoped CategoryTheory.MonObj in
include hR hW h he in
theorem averagedMatching (F : Inputs.{0}) {hG : IsConnectedReductive G}
    (hτ : IsQuasiSemisimple τ 1) (hreg : SplitRegular τ) (M : EllipticMeasures hG τ)
    (hf : IsTest hG f) (hg : B.TestFunction D g) :
    m.AveragedMatching M g f :=
  averaged F hτ hreg M m hf hg (C.matchesTranslates O R a t «μ» dt hR hz A hW h he)

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed.Lifts
