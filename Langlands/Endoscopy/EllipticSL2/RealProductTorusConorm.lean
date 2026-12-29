import Langlands.Endoscopy.EllipticSL2.RealProductTorusMatching

/-! # Orbital decompositions with independently chosen torus sums -/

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

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

variable {L : QuasiSplitChart K} {G : GroupScheme (Spec (CommRingCat.of K))}
  {τ : G ≅ G} {D : TwistedInnerForm τ L} {B : EllipticEndoscopy L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {m : B.Measures D ha} {f : Test G} {g : B.FunctionSpace D}
  {P : positiveTwistedCentre τ → PureSource I S →₀ ℂ}
  {Q : positiveTwistedCentre τ → PureTorus r d S →₀ ℂ}

/-- Decompositions of the orbital integrals of the corresponding translates of
the fixed tests `f` and `g`. The coefficients for each linked pair and choice
of orbital data must work simultaneously at every translate. -/
def TorusConorms (W : Set (Coordinates S)) (m : B.Measures D ha)
    (f : Test G) (g : B.FunctionSpace D) (P : positiveTwistedCentre τ → PureSource I S →₀ ℂ)
    (Q : positiveTwistedCentre τ → PureTorus r d S →₀ ℂ) : Prop :=
  ∀ (U : AdmissibleTriple D) (q : B.M.FPoints D), U.A.Links B D U.point q →
    ∀ R : B.OrbitalData D q, ∃ (b : Row d W →₀ ℂ)
        (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ),
      CalibratedOrbits r a t μ dt π hz A p c ∧
      (∀ l, U.pair.orbital (translate l f) =
        Finsupp.linearCombination ℂ (sourceExpansion r hz A p a t b μ dt) (P l)) ∧
      (∀ l, R.orbital (shift B D (m.n l) g) =
        Finsupp.linearCombination ℂ (torusExpansion r c b (z := z) π) (Q l))

theorem QuadraticConorms.direct
    (h : QuadraticConorms r hz A π a t μ dt W m f g P) :
    MatchesTranslates m f g := by
  intro l U q link R
  obtain ⟨b, p, c, hp, hf, hg⟩ := h U q link R
  rw [hf, hg, sourceExpansion_eq_transferred r a t μ dt π c b hz A p hp]

namespace TorusConorms

variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
  (h : TorusConorms r hz A π a t μ dt W m f g P Q)
  (he : ∀ l, RegularAgreement r a t μ dt W (P l) (Q l))

include hW he in
theorem iff_quadraticConorms :
    TorusConorms r hz A π a t μ dt W m f g P Q ↔
      QuadraticConorms r hz A π a t μ dt W m f g P := by
  constructor
  · intro ht U q link R
    obtain ⟨b, p, c, hp, hf, hg⟩ := ht U q link R
    refine ⟨b, p, c, hp, hf, fun l => ?_⟩
    exact (hg l).trans
      (torusExpansion_of_regularAgreement r a t μ dt (P l) (Q l) π c b (z := z) hW (he l))
  · intro ht U q link R
    obtain ⟨b, p, c, hp, hf, hg⟩ := ht U q link R
    refine ⟨b, p, c, hp, hf, fun l => ?_⟩
    exact (hg l).trans
      (torusExpansion_of_regularAgreement r a t μ dt (P l) (Q l) π c b (z := z) hW (he l)).symm

include hW h in
theorem conormSums :
    ConormSums m f g (torusRows r d W) (fun l => (P l).mapDomain (torusPair r a t μ dt)) Q := by
  intro U q link R
  obtain ⟨b, p, c, hp, hf, hg⟩ := h U q link R
  refine ⟨torusExpansion r c b (z := z) π, torusExpansion_interpolates r hW π c b,
    fun l => ?_, hg⟩
  rw [hf, sourceExpansion_eq_transferred r a t μ dt π c b hz A p hp]
  exact (Finsupp.linearCombination_mapDomain ℂ (v' := torusExpansion r c b (z := z) π)
    (torusPair r a t μ dt) (P l)).symm

include hW h he in
theorem matchesTranslates : MatchesTranslates m f g :=
  QuadraticConorms.direct r hz A π a t μ dt
    ((iff_quadraticConorms r hz A π a t μ dt hW he).mp h)

include hW h in
theorem matchesTranslates_of_move (χ : positiveTwistedCentre τ →* ℂˣ)
    (move : positiveTwistedCentre τ → (Row d W → ℂ) → Row d W → ℂ)
    (hs : ∀ l, Finsupp.linearCombination ℂ (groupRows r a t μ dt W) (P l) =
      move l (Finsupp.linearCombination ℂ (groupRows r a t μ dt W) (P 1)))
    (ht : ∀ l, Finsupp.linearCombination ℂ (torusRows r d W) (Q l) =
      (χ l : ℂ) • move l (Finsupp.linearCombination ℂ (torusRows r d W) (Q 1)))
    (h1 : RegularAgreement r a t μ dt W (P 1) (Q 1)) (hG : IsConnectedReductive G)
    {n : ℕ} (hn : n ≠ 0) (hc : ∀ l, χ l ^ n = 1) : MatchesTranslates m f g := by
  refine (conormSums r hz A π a t μ dt hW h).matchesTranslates_of_exponent
    (a := χ) (AlignedSums.of_move move ?_ ht ?_) hG hn hc
  · intro l
    simpa only [Finsupp.linearCombination_mapDomain, ← groupRows_eq] using hs l
  · exact (Eq.symm (regularAgreement_mapDomain r a t μ dt (P 1) (W := W))).trans h1

open scoped CategoryTheory.MonObj in
include hW h he in
theorem averagedMatching (F : Inputs.{0}) {hG : IsConnectedReductive G}
    (hτ : IsQuasiSemisimple τ 1) (hreg : SplitRegular τ) (M : EllipticMeasures hG τ)
    (hf : IsTest hG f) (hg : B.TestFunction D g) :
    m.AveragedMatching M g f :=
  averaged F hτ hreg M m hf hg (matchesTranslates r hz A π a t «μ» dt hW h he)

end TorusConorms
end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
