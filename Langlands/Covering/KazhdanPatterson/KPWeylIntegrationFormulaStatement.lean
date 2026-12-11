import Langlands.Covering.KazhdanPatterson.KPKazhdanDensityStatement
import Langlands.BaseChange.WeylIntegrationData

/-! # The Weyl integration formula on the Kazhdan–Patterson covers

The statement `KPWeylIntegrationFormulaStatement`: the Weyl integration formula on the
Kazhdan–Patterson cover `G̃` of `GL_r(F)` for products `χ f` of a genuine conjugation-invariant
function `χ` and an anti-genuine function `f`, as Flicker and Kazhdan use it (*Metaplectic
correspondence*, (14.1)). The integral of `χ f` over `G̃` is a sum over representatives `T` of
the conjugacy classes of maximal tori of `GL_r(F)` of integrals over the preimage `T̃` of
`|D(t)| / |W(T)| · χ(t) · O(t, f)`, and only good regular elements of `T̃` contribute.

The statement is not proved here. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Topology
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.JacquetLanglands (IsRegularSemisimple)
open Langlands.TraceFormula (twistedCentralizer twistedOrbitFunction orbitalIntegral)
open Langlands.Induction (LeftQuotient)
open Langlands.BaseChange (WeylTorus)
open scoped Classical

attribute [local instance] Langlands.trivialCoefficientAction
attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

/-- **The Weyl integration formula on the Kazhdan–Patterson covers.** Let `F` be a
nonarchimedean local field containing `n` distinct `n`-th roots of unity, `r ≥ 1`, `c` an
integer, and `G̃` the Kazhdan–Patterson cover of `GL_r(F)` with twist `c`, built from the
Hilbert symbol or its inverse, with the topology of local splitting data `D` and its Borel
σ-algebra. Let `ε` be a faithful character of `μ_n(F)`, `μ` a Haar measure on `G̃`, `S` a set of
representatives of the conjugacy classes of maximal tori `T` of `GL_r(F)`, and `μT` Haar
measures on the preimages `T̃` of these tori in `G̃`.

There are measures on the centralizers in `G̃` of the good elements of `T̃` over regular
semisimple elements, equal to `μT` (these centralizers are `T̃`), Haar and right invariant, and
quotient measures compatible with them and with `μ`, such that for every function `χ` on `G̃`
that is genuine (`χ(ζ g) = ε(ζ) χ(g)`) and invariant under conjugation and every function `f`
that is anti-genuine (`f(ζ g) = ε(ζ)⁻¹ f(g)`) with `χ f` integrable:
the orbital integrals of `χ f` converge at almost every good regular point of each `T̃`, the
functions `t ↦ |D(t)| / |W(T)| · O(t, χ f)` (set to `0` off the good regular points) are
integrable, the sum over `T` of their `L¹` norms converges, and
`∫ χ f dμ = ∑_T ∫_{T̃} |D(t)| / |W(T)| · O(t, χ f) dμT(t)`. -/
def KPWeylIntegrationFormulaStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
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
    -- The preimage `T̃` of a maximal torus `T` of `GL_r(F)`.
    let lift : WeylTorus F r → Subgroup G.Extension := fun T => T.val.comap (projection G)
    -- The good elements of `T̃` over regular semisimple elements.
    let IsGoodRegular : G.Extension → Prop := fun t =>
      IsRegularSemisimple (projection G t) ∧ IsGoodCoverElement (projection G) t
    ∀ (μ : Measure G.Extension) [μ.IsHaarMeasure]
      (S : Set (WeylTorus F r)), WeylTorus.IsRepresentativeSet S →
    ∀ (μT : ∀ T : S, Measure (lift T.val)), (∀ T : S, (μT T).IsHaarMeasure) →
      ∃ (μC : ∀ (T : S) (t : lift T.val),
          Measure (twistedCentralizer (MonoidHom.id G.Extension) t.val))
        (ν : ∀ (T : S) (t : lift T.val),
          Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G.Extension) t.val))),
        (∀ (T : S) (t : lift T.val), IsGoodRegular t.val →
          ∃ (_ : (μC T t).IsHaarMeasure) (_ : (μC T t).IsMulRightInvariant),
            Measure.map Subtype.val (μC T t) = Measure.map Subtype.val (μT T) ∧
            QuotientIntegration.IsCompatible (twistedCentralizer (MonoidHom.id G.Extension) t.val)
              μ (μC T t) (ν T t)) ∧
        ∀ χ f : G.Extension → ℂ,
          (∀ (a : rootsOfUnity n F) (g : G.Extension), χ (inl G a * g) = (ε.val a : ℂ) * χ g) →
          (∀ x g : G.Extension, χ (x⁻¹ * g * x) = χ g) →
          (∀ (a : rootsOfUnity n F) (g : G.Extension),
            f (inl G a * g) = ((ε.val a)⁻¹ : ℂˣ) * f g) →
          Integrable (fun g => χ g * f g) μ →
            (∀ T : S, ∀ᵐ (t : lift T.val) ∂μT T, IsGoodRegular t.val →
              Integrable
                (twistedOrbitFunction (MonoidHom.id G.Extension) t.val (fun g => χ g * f g))
                (ν T t)) ∧
            let integrand (T : S) (t : lift T.val) : ℂ :=
              if IsGoodRegular t.val then
                (WeylTorus.integrationWeight T.val ⟨projection G t.val, t.property⟩ : ℂ) *
                  orbitalIntegral t.val (ν T t) (fun g => χ g * f g)
              else 0
            (∀ T : S, Integrable (integrand T) (μT T)) ∧
            Summable (fun T : S => ∫ t, ‖integrand T t‖ ∂μT T) ∧
            (∫ g, χ g * f g ∂μ) = ∑' T : S, ∫ t, integrand T t ∂μT T

end Langlands.KazhdanPatterson
