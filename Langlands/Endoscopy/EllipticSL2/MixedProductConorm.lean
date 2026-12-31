import Langlands.Endoscopy.EllipticSL2.MixedProductExpansion
import Langlands.Endoscopy.EllipticSL2.RealProductTorusConorm

/-! # Mixed products at conorms of a fixed family of translates -/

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

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  (r : I ↪ RealPlace K) {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype H] [DecidableEq J]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (π : H → J) (N : Choices d S)
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

variable {L : QuasiSplitChart K} {G : GroupScheme (Spec (CommRingCat.of K))}
  {τ : G ≅ G} {D : TwistedInnerForm τ L} {B : EllipticEndoscopy L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {m : B.Measures D ha} {f : Test G} {g : B.FunctionSpace D}
  {P : positiveTwistedCentre τ → Source I S →₀ ℂ}
  {Q : positiveTwistedCentre τ → Target r d S →₀ ℂ}

/-- One decomposition for each linked pair and choice of orbital data, valid
simultaneously on corresponding translates of the fixed tests. -/
def Conorms (W : Set (Coordinates S)) (m : B.Measures D ha)
    (f : Test G) (g : B.FunctionSpace D) (P : positiveTwistedCentre τ → Source I S →₀ ℂ)
    (Q : positiveTwistedCentre τ → Target r d S →₀ ℂ) : Prop :=
  ∀ (U : AdmissibleTriple D) (q : B.M.FPoints D), U.A.Links B D U.point q →
    ∀ R : B.OrbitalData D q, ∃ (b : Row d W →₀ ℂ)
        (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ),
      CalibratedOrbits r a t μ dt π hz A p c ∧
      (∀ l, U.pair.orbital (translate l f) =
        Finsupp.linearCombination ℂ (orbitalExpansion r b N a t μ dt hz A p) (P l)) ∧
      (∀ l, R.orbital (shift B D (m.n l) g) =
        Finsupp.linearCombination ℂ (expansion r π c b z) (Q l))

namespace Conorms

theorem iff_torusConorms :
    Conorms r hz A π N a t μ dt W m f g P Q ↔
      TorusConorms r hz A π a t μ dt W m f g
        (fun l => (P l).mapDomain (ambientSource N)) (fun l => (Q l).mapDomain (ambientTarget r)) := by
  simp only [Conorms, TorusConorms, Finsupp.linearCombination_mapDomain,
    orbitalExpansion_eq_ambient, expansion_eq_ambient]

theorem matchesTranslates_transfer (h : Conorms r hz A π N a t μ dt W m f g P
    (fun l => (P l).mapDomain (transferPair r N a t μ dt))) : MatchesTranslates m f g := by
  intro l U q link R
  obtain ⟨b, p, c, hp, hf, hg⟩ := h U q link R
  rw [hf, hg, Finsupp.linearCombination_mapDomain,
    orbitalExpansion_eq_transfer r π c b N a t μ dt hz A p hp]

variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
  (h : Conorms r hz A π N a t μ dt W m f g P Q)
  (he : ∀ l, RegularAgreement r N a t μ dt W (P l) (Q l))

include hW he in
theorem iff_transfer :
    Conorms r hz A π N a t μ dt W m f g P Q ↔
    Conorms r hz A π N a t μ dt W m f g P
      (fun l => (P l).mapDomain (transferPair r N a t μ dt)) := by
  have eq (b : Row d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ) (l : positiveTwistedCentre τ) :
      Finsupp.linearCombination ℂ (expansion r π c b z)
        ((P l).mapDomain (transferPair r N a t μ dt)) =
      Finsupp.linearCombination ℂ (expansion r π c b z) (Q l) := by
    apply (expansion_interpolates r π c b (z := z) hW).finiteSums.eq
    rw [Finsupp.linearCombination_mapDomain, ← groupRows_eq]
    exact he l
  simp only [Conorms, eq]

include hW h in
theorem conormSums :
    ConormSums m f g (rows r d W) (fun l => (P l).mapDomain (transferPair r N a t μ dt)) Q := by
  intro U q link R
  obtain ⟨b, p, c, hp, hf, hg⟩ := h U q link R
  refine ⟨expansion r π c b z, expansion_interpolates r π c b hW, fun l => ?_, hg⟩
  rw [hf, Finsupp.linearCombination_mapDomain,
    orbitalExpansion_eq_transfer r π c b N a t μ dt hz A p hp]

include hW h he in
theorem matchesTranslates : MatchesTranslates m f g :=
  matchesTranslates_transfer r hz A π N a t μ dt ((iff_transfer r hz A π N a t μ dt hW he).mp h)

include hW h in
theorem matchesTranslates_of_move (χ : positiveTwistedCentre τ →* ℂˣ)
    (move : positiveTwistedCentre τ → (Row d W → ℂ) → Row d W → ℂ)
    (hs : ∀ l, Finsupp.linearCombination ℂ (groupRows r N a t μ dt W) (P l) =
      move l (Finsupp.linearCombination ℂ (groupRows r N a t μ dt W) (P 1)))
    (ht : ∀ l, Finsupp.linearCombination ℂ (rows r d W) (Q l) =
      (χ l : ℂ) • move l (Finsupp.linearCombination ℂ (rows r d W) (Q 1)))
    (h1 : RegularAgreement r N a t μ dt W (P 1) (Q 1)) (hG : IsConnectedReductive G)
    {n : ℕ} (hn : n ≠ 0) (hc : ∀ l, χ l ^ n = 1) : MatchesTranslates m f g := by
  refine (conormSums r hz A π N a t μ dt hW h).matchesTranslates_of_exponent
    (a := χ) (AlignedSums.of_move move ?_ ht ?_) hG hn hc
  · intro l
    simpa only [Finsupp.linearCombination_mapDomain, ← groupRows_eq] using hs l
  · rw [Finsupp.linearCombination_mapDomain, ← groupRows_eq]
    exact h1

open scoped CategoryTheory.MonObj in
include hW h he in
theorem averagedMatching (F : Inputs.{0}) {hG : IsConnectedReductive G}
    (hτ : IsQuasiSemisimple τ 1) (hreg : SplitRegular τ) (M : EllipticMeasures hG τ)
    (hf : IsTest hG f) (hg : B.TestFunction D g) :
    m.AveragedMatching M g f :=
  averaged F hτ hreg M m hf hg (matchesTranslates r hz A π N a t «μ» dt hW h he)

end Conorms
end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
