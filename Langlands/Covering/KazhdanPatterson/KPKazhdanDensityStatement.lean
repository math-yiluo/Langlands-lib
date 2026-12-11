import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.TraceFormula.TwistedOrbital
import Langlands.Analysis.Local.QuotientMeasure
import Langlands.Representation.Classification.Tempered

/-! # Kazhdan's density theorem for the Kazhdan–Patterson covers

The good elements of a central extension (`IsGoodCoverElement`, Li, *La formule des traces pour
les revêtements de groupes réductifs connexes II*, §5.5) and the statement
`KPKazhdanDensityStatement` of Li's Théorème 5.8.10, the analogue of Kazhdan's "Theorem 0", for
the Kazhdan–Patterson covers of `GL_r(F)`: for an anti-genuine Schwartz–Bruhat function `f` on
the cover, the following are equivalent: `f` is a sum of differences `h - h^y` of anti-genuine
functions and their conjugates; the orbital integrals of `f` vanish at the good regular
semisimple elements; the characters of the irreducible genuine representations vanish on `f`;
the characters of the irreducible genuine tempered representations vanish on `f`.

The statement is not proved here. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Topology HarmonicAnalysis
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.JacquetLanglands (IsRegularSemisimple)
open Langlands.TraceFormula (twistedCentralizer orbitalIntegral)
open Langlands.Induction (LeftQuotient)

attribute [local instance] Langlands.trivialCoefficientAction

/-- An element `γ` of a group `E` with a homomorphism `p : E →* G` is *good* (Li 2012, §5.5,
"bon") when its centralizer is the full preimage of the centralizer of `p γ`: every `x` such
that `p x` commutes with `p γ` commutes with `γ`. -/
def IsGoodCoverElement {E G : Type*} [Group E] [Group G] (p : E →* G) (γ : E) : Prop :=
  ∀ x : E, Commute (p x) (p γ) → Commute x γ

/-- **Li, Théorème 5.8.10, for the Kazhdan–Patterson covers.** Let `F` be a nonarchimedean
local field of characteristic zero containing `n` distinct `n`-th roots of unity, `r ≥ 1`, `c`
an integer, and `G̃` the Kazhdan–Patterson cover of `GL_r(F)` with twist `c`, built from the
Hilbert symbol or its inverse, with the topology of local splitting data `D` and its Borel
σ-algebra. Let `ε` be a faithful character of `μ_n(F)`, `μ` a Haar measure on `G̃`, and `f` a
Schwartz–Bruhat function on `G̃` that is anti-genuine: `f(ζ g) = ε(ζ)⁻¹ f(g)` for `ζ ∈ μ_n(F)`.
The following are equivalent:

1. `f` lies in the complex span of the functions `x ↦ h x - h (y⁻¹ x y)` with `h` an
   anti-genuine Schwartz–Bruhat function and `y ∈ G̃`;
2. for every good element `γ` of `G̃` over a regular semisimple element, every Haar measure on the
   centralizer of `γ` and every quotient measure compatible with it and with `μ`, the orbital
   integral of `f` at `γ` vanishes;
3. for every irreducible admissible representation `π` of `G̃` on which `μ_n(F)` acts through
   `ε`, the distribution character of `π` vanishes at `f`;
4. the same for those `π` that are moreover tempered. -/
def KPKazhdanDensityStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ r : ℕ, 0 < r →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G.Extension := borel G.Extension
    haveI : BorelSpace G.Extension := ⟨rfl⟩
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    let IsAntiGenuine : (G.Extension → ℂ) → Prop := fun h =>
      ∀ (a : rootsOfUnity n F) (g : G.Extension), h (inl G a * g) = ((ε.val a)⁻¹ : ℂˣ) * h g
    ∀ (μ : Measure G.Extension) [μ.IsHaarMeasure] (f : SchwartzBruhat G.Extension),
      IsAntiGenuine f →
      List.TFAE
        [(f : G.Extension → ℂ) ∈ Submodule.span ℂ
            {φ : G.Extension → ℂ | ∃ (h : SchwartzBruhat G.Extension) (y : G.Extension),
              IsAntiGenuine h ∧ φ = fun x => h x - h (y⁻¹ * x * y)},
          ∀ γ : G.Extension, IsRegularSemisimple (projection G γ) →
            IsGoodCoverElement (projection G) γ →
            letI : MeasurableSpace
                (LeftQuotient (twistedCentralizer (MonoidHom.id G.Extension) γ)) := borel _
            haveI : BorelSpace
                (LeftQuotient (twistedCentralizer (MonoidHom.id G.Extension) γ)) := ⟨rfl⟩
            ∀ (μγ : Measure (twistedCentralizer (MonoidHom.id G.Extension) γ))
              [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
              (νγ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G.Extension) γ))),
              QuotientIntegration.IsCompatible (twistedCentralizer (MonoidHom.id G.Extension) γ)
                  μ μγ νγ →
                orbitalIntegral γ νγ (f : G.Extension → ℂ) = 0,
          ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
            (π : Representation ℂ G.Extension W) (hπ : IsAdmissible π), π.IsIrreducible →
            (∀ (a : rootsOfUnity n F) (w : W), π (inl G a) w = (ε.val a : ℂ) • w) →
              Character.distribution μ π hπ f = 0,
          ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
            (π : Representation ℂ G.Extension W) (hπ : IsAdmissible π), π.IsIrreducible →
            (∀ (a : rootsOfUnity n F) (w : W), π (inl G a) w = (ε.val a : ℂ) • w) →
            (∀ (μZ : Measure Q) [μZ.IsHaarMeasure], IsTemperedModCenter π μZ) →
              Character.distribution μ π hπ f = 0]

end Langlands.KazhdanPatterson
