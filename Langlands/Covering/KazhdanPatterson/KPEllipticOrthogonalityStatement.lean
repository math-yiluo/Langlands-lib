import Langlands.Covering.KazhdanPatterson.KPKazhdanDensityStatement
import Langlands.BaseChange.WeylIntegrationData
import Langlands.JacquetLanglands.RegularElliptic
import Langlands.Representation.MatrixCoefficient.ModuloCenter

/-! # Elliptic orthogonality of square-integrable characters on the Kazhdan–Patterson covers

The statement `KPEllipticOrthogonalityStatement`: the orthogonality relations for the characters
of irreducible genuine square-integrable representations of the Kazhdan–Patterson cover `G̃` of
`GL_r(F)`, for the elliptic inner product of Flicker and Kazhdan (*Metaplectic correspondence*,
§24, and its use in §§25–26). For two such representations `ρ`, `π` with the same central
character,
`∑_T |W(T)|⁻¹ vol(T̃/Z̃)⁻¹ ∫_{T̃/Z̃} |D(t)| Θ_ρ(t) conj Θ_π(t) dt`
is `1` if `ρ ≅ π` and `0` otherwise; the sum runs over the conjugacy classes of elliptic maximal
tori `T` of `GL_r(F)`, `T̃` is the preimage of `T` in `G̃` and `Z̃` the centre of `G̃`.

The statement is not proved here. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Topology
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.JacquetLanglands (IsRegularSemisimple IsRegularElliptic HasCharacterValue)
open Langlands.BaseChange (WeylTorus)
open scoped Classical

attribute [local instance] Langlands.trivialCoefficientAction

/-- **Elliptic orthogonality on the Kazhdan–Patterson covers.** Let `F` be a nonarchimedean
local field of characteristic zero containing `n` distinct `n`-th roots of unity, `r ≥ 1`, `c`
an integer, and `G̃` the Kazhdan–Patterson cover of `GL_r(F)` with twist `c`, built from the
Hilbert symbol or its inverse, with the topology of local splitting data `D`. Let `ε` be a
faithful character of `μ_n(F)`, `μZ` a Haar measure on `G̃ / Z(G̃)`, `S` a set of
representatives of the conjugacy classes of maximal tori `T` of `GL_r(F)`, and `νT` Haar
measures on the quotients `T̃ / Z(G̃)` of the preimages `T̃` of the tori by the centre of `G̃`
(Borel σ-algebras).

Let `ρ`, `π` be irreducible representations of `G̃`, square integrable modulo the centre, on
which `μ_n(F)` acts through `ε`, with the same unitary central character, and let `Θρ`, `Θπ`
give their character values at the elements of `G̃` over regular elliptic elements of `GL_r(F)`.
Then the elliptic tori in `S` are finitely many; for each elliptic `T ∈ S` the function
`t ↦ |D(t)| / |W(T)| · Θρ(t) · conj Θπ(t)` on `T̃`, set to `0` off the good regular elements,
descends to an integrable function `p T` on `T̃ / Z(G̃)`; and
`∑_T (νT T)(univ)⁻¹ ∫ p T dνT = 1` if `ρ ≅ π` and `0` otherwise. -/
def KPEllipticOrthogonalityStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F]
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
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    -- The preimage `T̃` of a maximal torus `T` of `GL_r(F)`.
    let lift : WeylTorus F r → Subgroup G.Extension := fun T => T.val.comap (projection G)
    -- The quotient `T̃ / Z(G̃)`.
    let QT : WeylTorus F r → Type := fun T =>
      lift T ⧸ (Subgroup.center G.Extension).subgroupOf (lift T)
    letI : ∀ T, MeasurableSpace (QT T) := fun _ => borel _
    haveI : ∀ T, BorelSpace (QT T) := fun _ => ⟨rfl⟩
    -- Elliptic tori: centralizers of regular elliptic elements.
    let IsElliptic : WeylTorus F r → Prop := fun T =>
      ∃ g, IsRegularElliptic g ∧ Langlands.BaseChange.glCentralizer g = T.val
    -- The good elements of `G̃` over regular semisimple elements.
    let IsGoodRegular : G.Extension → Prop := fun t =>
      IsRegularSemisimple (projection G t) ∧ IsGoodCoverElement (projection G) t
    ∀ (μZ : Measure Q) [μZ.IsHaarMeasure]
      (S : Set (WeylTorus F r)), WeylTorus.IsRepresentativeSet S →
    ∀ (νT : ∀ T : S, Measure (QT T.val)), (∀ T : S, (νT T).IsHaarMeasure) →
    ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ G.Extension V) (π : Representation ℂ G.Extension W)
      (hρ : IsSquareIntegrableModCenter ρ μZ) (hπ : IsSquareIntegrableModCenter π μZ),
      ρ.IsIrreducible → π.IsIrreducible →
      (∀ (a : rootsOfUnity n F) (v : V), ρ (inl G a) v = (ε.val a : ℂ) • v) →
      (∀ (a : rootsOfUnity n F) (w : W), π (inl G a) w = (ε.val a : ℂ) • w) →
      ∀ (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π),
        cρ.character = cπ.character →
      ∀ Θρ Θπ : G.Extension → ℂ,
        (∀ g, IsRegularElliptic (projection G g) → HasCharacterValue ρ hρ.1 g (Θρ g)) →
        (∀ g, IsRegularElliptic (projection G g) → HasCharacterValue π hπ.1 g (Θπ g)) →
        {T : S | IsElliptic T.val}.Finite ∧
        ∃ p : ∀ T : {T : S // IsElliptic T.val}, QT T.val.val → ℂ,
          (∀ (T : {T : S // IsElliptic T.val}) (t : lift T.val.val),
            p T (QuotientGroup.mk t) =
              if IsGoodRegular t.val then
                (WeylTorus.integrationWeight T.val.val ⟨projection G t.val, t.property⟩ : ℂ) *
                  Θρ t.val * star (Θπ t.val)
              else 0) ∧
          (∀ T : {T : S // IsElliptic T.val}, Integrable (p T) (νT T.val)) ∧
          ∑' T : {T : S // IsElliptic T.val},
              (((νT T.val) Set.univ).toReal : ℂ)⁻¹ * ∫ q, p T q ∂νT T.val =
            if Nonempty (ρ.Equiv π) then 1 else 0

end Langlands.KazhdanPatterson
