import Langlands.BaseChange.Unitary.SimilitudeEtaleHaar
import Langlands.BaseChange.Unitary.SimilitudeRegularTestWindow
import Langlands.BaseChange.Unitary.SimilitudeRegularParameter
import Langlands.BaseChange.Unitary.SimilitudeRationalClasses

/-! # Local measures and matching tests at arbitrary finite places -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 3000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 110000

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Topology
open _root_.Algebra
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.HarmonicAnalysis
open scoped CategoryTheory.MonObj
open MeasureTheory MeasureTheory.Measure Topology
open Langlands.ModularCharacter Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X]
private theorem exists_normalized_at_haar (ambient : Measure X) [ambient.IsHaarMeasure] (θ : X →* X) (hθ : Continuous θ)
    (hX : ∀ x : X, modularCharacter x = 1)
    (hC : ∀ x : X,
      letI : LocallyCompactSpace (twistedCentralizer θ x) :=
        (isClosed_twistedCentralizer θ hθ x).locallyCompactSpace
      ∀ a : twistedCentralizer θ x, modularCharacter a = 1) :
    ∃ m : SimilitudeLocalOrbitalMeasures θ ambient,
      m.Normalized := by
  let : ambient.IsMulRightInvariant := isMulRightInvariant_of_modularCharacter_eq_one hX ambient
  let _ (x : X) : LocallyCompactSpace (twistedCentralizer θ x) :=
    (isClosed_twistedCentralizer θ hθ x).locallyCompactSpace
  let _ (x : X) : SecondCountableTopology (twistedCentralizer θ x) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  let ν (x : X) := similitudeCentralizerHaar (twistedCentralizer θ x)
  have hν (x : X) : (ν x).IsMulRightInvariant :=
    isMulRightInvariant_of_modularCharacter_eq_one (hC x) (ν x)
  obtain ⟨o, ho⟩ := exists_regularOrbitalMeasures_of_centralizer θ ambient (X := Set.univ)
    (fun x => ν x.val) (fun x => isClosed_twistedCentralizer θ hθ x.val)
    (fun _ => inferInstance) (fun x => hν x.val)
  refine ⟨{ haar := inferInstance
            rightInvariant := ‹ambient.IsMulRightInvariant›
            centralizer := fun x => o.centralizer ⟨x, Set.mem_univ _⟩
            centralizerHaar := fun x => o.haar ⟨x, Set.mem_univ _⟩
            centralizerRightInvariant := fun x => o.rightInvariant ⟨x, Set.mem_univ _⟩
            quotient := fun x => o.quotient ⟨x, Set.mem_univ _⟩
            compatible := fun x => o.compatible ⟨x, Set.mem_univ _⟩ }, ?_⟩
  intro x hx
  refine (congrFun ho ⟨x, Set.mem_univ _⟩).trans ?_
  change similitudeCentralizerHaar (twistedCentralizer θ x) = hx.haar
  rw [similitudeCentralizerHaar, dite_eq_left hx]
variable {k M L B : Type}
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l) (v : Langlands.Global.FinitePlace k)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "Gv" => PlaceGroupPoints k G (Sum.inr v)
local notation "Hv" => PlaceGroupPoints k H (Sum.inr v)
local notation "P" => placeCompletion k (Sum.inr v)
set_option quotPrecheck false in
local notation "θ" => GroupScheme.affinePointsTarget H (τ).asIso.hom P

private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L G
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L G
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L G).X
private local instance : IsTopologicalGroup Hv := (H).affinePointsIsTopologicalGroup P
private local instance : LocallyCompactSpace Hv := (H).affinePointsLocallyCompactSpace P
private local instance : T2Space Hv := (H).affinePointsT2Space P
private local instance : SecondCountableTopology P := finiteCompletion_secondCountableTopology k v
private local instance : SecondCountableTopology Hv := (H).affinePointsSecondCountableTopology P
private local instance : SecondCountableTopology Gv := (G).affinePointsSecondCountableTopology P

/-- Normalized measures with transport on every regular fibre, for prescribed
ambient Haar measures at an arbitrary finite place. -/
structure SimilitudeFiniteOrbitalData (b : Measure Gv) (c : Measure Hv) where
  m : SimilitudeLocalOrbitalMeasures (MonoidHom.id Gv) b
  m' : SimilitudeLocalOrbitalMeasures θ c
  ordinary : m.Normalized
  twisted : m'.Normalized
  transport : ∀ g : Gv, IsSimilitudeRegularAt iG v false g →
    (∀ x, SimilitudeStablyConjugate g x → SimilitudeOrdinaryMeasureTransport v m g x) ∧
    (∀ u, IsSimilitudeStableNorm j τ l g u → SimilitudeNormMeasureTransport j τ l v m m' g u)

theorem nonempty_similitudeFiniteOrbitalData (b : Measure Gv) (c : Measure Hv)
    (hb : b.IsHaarMeasure) (hc : c.IsHaarMeasure) : Nonempty (SimilitudeFiniteOrbitalData D v b c) := by
  let : IsSimpleRing B := D.simple
  obtain ⟨hG, hC⟩ := finitePlace_similitude_modularCharacter_eq_one
    D.basis D.involution.involution v
  obtain ⟨hH, hZ⟩ := finitePlace_etaleSimilitude_modularCharacter_eq_one
    D.basis D.involution.involution v D.generator
  have hθ : Continuous θ := (H).continuous_affinePointsTarget P (τ).asIso.hom
  obtain ⟨m, hm⟩ := exists_normalized_at_haar b
    (MonoidHom.id Gv) continuous_id hG hC
  obtain ⟨m', hm'⟩ := exists_normalized_at_haar c θ hθ hH hZ
  refine ⟨⟨m, m', hm, hm', ?_⟩⟩
  intro g hg
  have h := largestCompact_of_isSimilitudeRegularAt iG v hg
  constructor
  · intro x hx
    obtain ⟨e, c, hc, he⟩ := exists_centralizerEquiv_of_similitudeStablyConjugateAt v iG hg hx
    exact ⟨e, c, hc, he, hm.map_centralizer hm continuous_id e h⟩
  · intro u hu
    obtain ⟨e, c, hc, he⟩ := exists_centralizerEquiv_of_similitudeStableNormAt v iG
      D.generator l D.cyclic hg hu
    exact ⟨e, c, hc, he, hm.map_centralizer hm' hθ e h⟩

set_option Elab.async false

/-- At the prescribed place the transport and finiteness clauses hold for
arbitrary functions when the local comparison is switched off. -/
theorem SimilitudeFiniteOrbitalData.match_prescribed
    {b : Measure Gv} {c : Measure Hv} (A : SimilitudeFiniteOrbitalData D v b c)
    (f : Gv → ℂ) (φ : Hv → ℂ) :
    SimilitudeLocalTestsMatch iG j τ l v A.m A.m' false f φ false := by
  intro x hx
  obtain ⟨ha, hb⟩ := A.transport x hx
  obtain ⟨r⟩ := nonempty_similitudeOrdinaryRepresentativesAt hx
  obtain ⟨s⟩ := nonempty_similitudeTwistedRepresentativesAt D.cyclic hx
  exact ⟨ha, hb, r, s, fun h => by contradiction, fun h => by contradiction⟩

/-- For a rational trace representative with an adelic norm lift, one can
match at any auxiliary finite place with ordinary stable sum one. -/
theorem SimilitudeFiniteOrbitalData.exists_match
    {b : Measure Gv} {c : Measure Hv} (A : SimilitudeFiniteOrbitalData D v b c)
    (g : RationalGroupPoints k G)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g))
    (y : AdelicGroupPoints k H) (hy : IsSimilitudeAdelicNormClass j τ l g y) :
    let x := atPlace k G (.inr v) (rational k G g)
    ∃ (f : SchwartzBruhat Gv) (φ : SchwartzBruhat Hv),
      SimilitudeLocalTestsMatch iG j τ l v A.m A.m' false f φ ∧
      ∀ r : SimilitudeFibreRepresentatives (MonoidHom.id Gv) (SimilitudeStablyConjugate x),
        (∑ z, A.m.value f (r.point z)) = 1 := by
  have h := isSimilitudeRegularAt_of_rational g iG D.v₁ v hg
  obtain ⟨f, φ, hm, _, _, hs⟩ := exists_similitudeMatchedPairWithin v iG D.generator l D.cyclic
    h (hy.2 v) (N := Set.univ) Filter.univ_mem A.m A.m' A.ordinary A.twisted A.transport
  refine ⟨f, φ, ?_, hs⟩
  intro x hx
  obtain ⟨ht, ht', r, s, eq, _⟩ := hm x hx
  exact ⟨ht, ht', r, s, eq, fun h => by contradiction⟩

end Langlands.BaseChange.Unitary
