import Langlands.Endoscopy.EllipticSL2.RealProductTorusConorm
import Langlands.Endoscopy.EllipticSL2.RealProductSourceExpansion

/-! # Comparing independent orbital decompositions at conorms -/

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

/-- At one pair of orbital data, expand all the corresponding translates of two
fixed global functions. The two regular coefficient vectors are independent. -/
def ConormExpansion (m : B.Measures D ha) (U : AdmissibleTriple D) {q : B.M.FPoints D}
    (R : B.OrbitalData D q) (b b' : Row d W →₀ ℂ)
    (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ)
    (f : Test G) (g : B.FunctionSpace D) (P : positiveTwistedCentre τ → PureSource I S →₀ ℂ)
    (Q : positiveTwistedCentre τ → PureTorus r d S →₀ ℂ) : Prop :=
  (∀ l, U.pair.orbital (translate l f) =
    Finsupp.linearCombination ℂ (sourceExpansion r hz A p a t b μ dt) (P l)) ∧
  (∀ l, R.orbital (shift B D (m.n l) g) =
    Finsupp.linearCombination ℂ (torusExpansion r c b' (z := z) π) (Q l))

omit [DecidableEq J] in
theorem sourceExpansion_eq_of_traceRow {b b' : Row d W →₀ ℂ}
    (hb : b.mapDomain (traceRow r) = b'.mapDomain (traceRow r))
    (p : J → (I → Bool) → LocalRow d W →₀ ℂ) :
    sourceExpansion r hz A p a t b μ dt = sourceExpansion r hz A p a t b' μ dt := by
  funext y
  exact congrArg (· + orbitalSum hz A (fun j e => finiteDistribution (p j e) y.2) y.1)
    (groupRows_sum_eq r a t μ dt hb y)

theorem torusConorms_iff_conormExpansion :
    TorusConorms r hz A π a t μ dt W m f g P Q ↔
      ∀ (U : AdmissibleTriple D) (q : B.M.FPoints D), U.A.Links B D U.point q →
        ∀ R : B.OrbitalData D q, ∃ (b b' : Row d W →₀ ℂ), ∃ p c,
          ConormExpansion r hz A π a t μ dt m U R b b' p c f g P Q ∧
          b.mapDomain (traceRow r) = b'.mapDomain (traceRow r) ∧
          CalibratedOrbits r a t μ dt π hz A p c := by
  constructor
  · intro h U q link R
    obtain ⟨b, p, c, hp, hf, hg⟩ := h U q link R
    exact ⟨b, b, p, c, ⟨hf, hg⟩, rfl, hp⟩
  · intro h U q link R
    obtain ⟨b, b', p, c, ⟨hf, hg⟩, hb, hp⟩ := h U q link R
    refine ⟨b', p, c, hp, ?_, hg⟩
    rwa [sourceExpansion_eq_of_traceRow r hz A a t μ dt hb p] at hf

variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
  {X : Type*} {F : X → Test G} {E : X → B.FunctionSpace D}
  {Y : X → positiveTwistedCentre τ → PureSource I S →₀ ℂ}
  {Z : X → positiveTwistedCentre τ → PureTorus r d S →₀ ℂ}
  (he : ∀ x l, RegularAgreement r a t μ dt W (Y x l) (Z x l))
  (hspan : Submodule.span ℂ (Set.range fun u : X × positiveTwistedCentre τ => Y u.1 u.2) = ⊤)
  (hinj : Function.Injective z) [∀ i, (dt i).IsHaarMeasure]

include hW he hspan hinj in
theorem ConormExpansion.compatible_of_matching
    {U : AdmissibleTriple D} {q : B.M.FPoints D} (link : U.A.Links B D U.point q)
    {R : B.OrbitalData D q} {b b' : Row d W →₀ ℂ}
    {p : J → (I → Bool) → LocalRow d W →₀ ℂ} {c : H → LocalRow d W →₀ ℂ}
    (hf : ∀ x, ConormExpansion r hz A π a t μ dt m U R b b' p c (F x) (E x) (Y x) (Z x))
    (hm : ∀ x, MatchesTranslates m (F x) (E x)) :
    b.mapDomain (traceRow r) = b'.mapDomain (traceRow r) ∧
      CalibratedOrbits r a t μ dt π hz A p c := by
  apply (sourceExpansion_eq_transferred_iff r a t μ dt hW hz A hinj π p c b b').mp
  have hlin : Finsupp.linearCombination ℂ (sourceExpansion r hz A p a t b μ dt) =
      Finsupp.linearCombination ℂ (transferredExpansion r (z := z) π a t μ dt c b') := by
    apply LinearMap.ext_on_range hspan
    rintro ⟨x, l⟩
    exact ((hf x).1 l).symm.trans (((hm x l U q link R).symm.trans ((hf x).2 l)).trans
      (torusExpansion_of_regularAgreement r a t μ dt (Y x l) (Z x l) π c b' hW (he x l)))
  funext y
  simpa only [Finsupp.linearCombination_single, one_smul] using
    DFunLike.congr_fun hlin (Finsupp.single y 1)

include hW he hspan hinj in
theorem matchesTranslates_iff_coefficients
    (hex : ∀ (U : AdmissibleTriple D) (q : B.M.FPoints D), U.A.Links B D U.point q →
      ∀ R : B.OrbitalData D q, ∃ (b b' : Row d W →₀ ℂ), ∃ p c, ∀ x,
        ConormExpansion r hz A π a t μ dt m U R b b' p c (F x) (E x) (Y x) (Z x)) :
    (∀ x, MatchesTranslates m (F x) (E x)) ↔
      ∀ (U : AdmissibleTriple D) (q : B.M.FPoints D), U.A.Links B D U.point q →
        ∀ (R : B.OrbitalData D q) (b b' : Row d W →₀ ℂ), ∀ p c,
          (∀ x, ConormExpansion r hz A π a t μ dt m U R b b' p c (F x) (E x) (Y x) (Z x)) →
          b.mapDomain (traceRow r) = b'.mapDomain (traceRow r) ∧
          CalibratedOrbits r a t μ dt π hz A p c := by
  constructor
  · intro hm U q link R b b' p c hf
    exact ConormExpansion.compatible_of_matching r hz A π a t μ dt hW he hspan hinj link hf hm
  · intro h x
    refine TorusConorms.matchesTranslates r hz A π a t μ dt hW ?_ (he x)
    apply (torusConorms_iff_conormExpansion r hz A π a t μ dt).mpr
    intro U q link R
    obtain ⟨b, b', p, c, hf⟩ := hex U q link R
    exact ⟨b, b', p, c, hf x, h U q link R b b' p c hf⟩

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
