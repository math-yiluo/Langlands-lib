import Langlands.Endoscopy.EllipticSL2.RealProductLiftedExpansion
import Langlands.Endoscopy.EllipticSL2.RealProductConormComparison

/-! # Lifted expansions at every corresponding central translate -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  (r : I ↪ RealPlace K) {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype H] [DecidableEq J]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (π : H → J)
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))

variable {Y V : I → Type} (E : ∀ i, Presentation (radicands r d i) (Y i) (V i))
  (σ : Row d W → ∀ i, V i) (Q : Row d W → ℂˣ) (κ : H → ∀ i, V i)
  (hσ : ∀ v, project E (σ v) = realPart r v) (hκ : ∀ k, project E (κ k) = z (π k))

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

variable {L : QuasiSplitChart K} {G : GroupScheme (Spec (CommRingCat.of K))}
  {τ : G ≅ G} {D : TwistedInnerForm τ L} {B : EllipticEndoscopy L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {m : B.Measures D ha} {f : Test G} {g : B.FunctionSpace D}
  {P : positiveTwistedCentre τ → PureSource I S →₀ ℂ}
  {T : positiveTwistedCentre τ → PureLift Y S →₀ ℂ}

/-- The orbital integrals of two fixed functions, expanded with the same coefficients at
all translates. The target uses actual values on the prescribed lifts. -/
def LiftedConormExpansion (m : B.Measures D ha) (U : AdmissibleTriple D) {q : B.M.FPoints D}
    (R : B.OrbitalData D q) (b b' : Row d W →₀ ℂ)
    (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ)
    (f : Test G) (g : B.FunctionSpace D) (P : positiveTwistedCentre τ → PureSource I S →₀ ℂ)
    (T : positiveTwistedCentre τ → PureLift Y S →₀ ℂ) : Prop :=
  (∀ l, U.pair.orbital (translate l f) =
    Finsupp.linearCombination ℂ (sourceExpansion r hz A p a t b μ dt) (P l)) ∧
  (∀ l, R.orbital (shift B D (m.n l) g) =
    Finsupp.linearCombination ℂ (liftedExpansion r E σ Q κ b' c) (T l))

omit [DecidableEq J] [BorelSpace (SL(2, ℝ))] [∀ i, (μ i).IsHaarMeasure] in
include hσ hκ in
theorem liftedConormExpansion_iff {U : AdmissibleTriple D} {q : B.M.FPoints D}
    {R : B.OrbitalData D q} {b b' : Row d W →₀ ℂ}
    {p : J → (I → Bool) → LocalRow d W →₀ ℂ} {c : H → LocalRow d W →₀ ℂ} :
    LiftedConormExpansion r hz A a t μ dt E σ Q κ m U R b b' p c f g P T ↔
      ConormExpansion r hz A π a t μ dt m U R b (scaleRegularMass (Q * (weight E ∘ σ)) b')
        p (scaleLiftMass r E κ c) f g P (fun l => (T l).mapDomain (descendPair r E)) := by
  simp only [LiftedConormExpansion, ConormExpansion, liftedExpansion_eq r E σ Q κ b' c π hσ hκ,
    Finsupp.linearCombination_mapDomain]

/-- Require a compatible expansion for each linked pair and each choice of orbital data. -/
def LiftedConorms (m : B.Measures D ha) (f : Test G) (g : B.FunctionSpace D)
    (P : positiveTwistedCentre τ → PureSource I S →₀ ℂ)
    (T : positiveTwistedCentre τ → PureLift Y S →₀ ℂ) : Prop :=
  ∀ (U : AdmissibleTriple D) (q : B.M.FPoints D), U.A.Links B D U.point q →
    ∀ R : B.OrbitalData D q, ∃ (b b' : Row d W →₀ ℂ), ∃ p c,
      LiftedConormExpansion r hz A a t μ dt E σ Q κ m U R b b' p c f g P T ∧
      b.mapDomain (traceRow r) = (scaleRegularMass (Q * (weight E ∘ σ)) b').mapDomain (traceRow r) ∧
      CalibratedOrbits r a t μ dt π hz A p (scaleLiftMass r E κ c)

namespace LiftedConorms

include hσ hκ in
theorem iff_torusConorms :
    LiftedConorms r hz A π a t μ dt E σ Q κ m f g P T ↔
      TorusConorms r hz A π a t μ dt W m f g P (fun l => (T l).mapDomain (descendPair r E)) := by
  rw [torusConorms_iff_conormExpansion r hz A π a t μ dt]
  constructor
  · intro h U q link R
    obtain ⟨b,b',p,c,hx,hb,hc⟩ := h U q link R
    exact ⟨b, _, p, _, (liftedConormExpansion_iff r hz A π a t μ dt E σ Q κ hσ hκ).mp hx, hb, hc⟩
  · intro h U q link R
    obtain ⟨b,b',p,c,hx,hb,hc⟩ := h U q link R
    obtain ⟨c',rfl⟩ := scaleLiftMass_surjective r E κ c
    refine ⟨b, scaleRegularMass (Q * (weight E ∘ σ))⁻¹ b', p, c', ?_⟩
    rw [liftedConormExpansion_iff r hz A π a t μ dt E σ Q κ hσ hκ, scaleRegularMass_inv]
    exact ⟨hx,hb,hc⟩

variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
  (h : LiftedConorms r hz A π a t μ dt E σ Q κ m f g P T)
  (he : ∀ l, LiftedAgreement r E a t μ dt σ (P l) (T l))

include hσ hκ hW he in
theorem iff_quadraticConorms :
    LiftedConorms r hz A π a t μ dt E σ Q κ m f g P T ↔
      QuadraticConorms r hz A π a t μ dt W m f g P := by
  rw [iff_torusConorms r hz A π a t μ dt E σ Q κ hσ hκ]
  exact TorusConorms.iff_quadraticConorms r hz A π a t μ dt hW
    (fun l => (liftedAgreement_iff r E a t μ dt σ hσ _ _).mp (he l))

include hσ hκ hW h he in
theorem matchesTranslates : MatchesTranslates m f g :=
  QuadraticConorms.direct r hz A π a t μ dt
    ((iff_quadraticConorms r hz A π a t μ dt E σ Q κ hσ hκ hW he).mp h)

open scoped CategoryTheory.MonObj in
include hσ hκ hW h he in
theorem averagedMatching (F : Inputs.{0}) {hG : IsConnectedReductive G}
    (hτ : IsQuasiSemisimple τ 1) (hreg : SplitRegular τ) (M : EllipticMeasures hG τ)
    (hf : IsTest hG f) (hg : B.TestFunction D g) :
    m.AveragedMatching M g f :=
  averaged F hτ hreg M m hf hg (matchesTranslates r hz A π a t «μ» dt E σ Q κ hσ hκ hW h he)

end LiftedConorms

variable [Nonempty I] [Fact (¬ IsSquare d)] [∀ i, (dt i).IsHaarMeasure]
  (hW : IsOpen W) (hinj : Function.Injective z)
  {X : Type*} {F : X → Test G} {Z : X → B.FunctionSpace D}
  {N : X → positiveTwistedCentre τ → PureSource I S →₀ ℂ}
  {M : X → positiveTwistedCentre τ → PureLift Y S →₀ ℂ}
  (he : ∀ x l, LiftedAgreement r E a t μ dt σ (N x l) (M x l))
  (hspan : Submodule.span ℂ (Set.range fun u : X × positiveTwistedCentre τ => N u.1 u.2) = ⊤)

include hσ hκ hW hinj he hspan in
theorem matchesTranslates_iff_liftedCoefficients
    (hex : ∀ (U : AdmissibleTriple D) (q : B.M.FPoints D), U.A.Links B D U.point q →
      ∀ R : B.OrbitalData D q, ∃ (b b' : Row d W →₀ ℂ), ∃ p c, ∀ x,
        LiftedConormExpansion r hz A a t μ dt E σ Q κ m U R b b' p c (F x) (Z x) (N x) (M x)) :
    (∀ x, MatchesTranslates m (F x) (Z x)) ↔
      ∀ (U : AdmissibleTriple D) (q : B.M.FPoints D), U.A.Links B D U.point q →
        ∀ (R : B.OrbitalData D q) (b b' : Row d W →₀ ℂ), ∀ p c,
          (∀ x, LiftedConormExpansion r hz A a t μ dt E σ Q κ m U R b b' p c
            (F x) (Z x) (N x) (M x)) →
          b.mapDomain (traceRow r) = (scaleRegularMass (Q * (weight E ∘ σ)) b').mapDomain (traceRow r) ∧
          CalibratedOrbits r a t μ dt π hz A p (scaleLiftMass r E κ c) := by
  constructor
  · intro hm U q link R b b' p c hx
    apply ConormExpansion.compatible_of_matching r hz A π a t μ dt hW
      (fun x l => (liftedAgreement_iff r E a t μ dt σ hσ _ _).mp (he x l)) hspan hinj link
      (R := R) (F := F) (E := Z) _ hm
    exact fun x => (liftedConormExpansion_iff r hz A π a t μ dt E σ Q κ hσ hκ).mp (hx x)
  · intro h x
    refine LiftedConorms.matchesTranslates r hz A π a t μ dt E σ Q κ hσ hκ hW ?_ (he x)
    intro U q link R
    obtain ⟨b,b',p,c,hx⟩ := hex U q link R
    exact ⟨b,b',p,c,hx x,h U q link R b b' p c hx⟩

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
