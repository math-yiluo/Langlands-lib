import Langlands.BaseChange.Unitary.SimilitudeFinitePlaceHaar
import Langlands.BaseChange.Unitary.SimilitudeGeometricCentralizers
import Langlands.BaseChange.Unitary.SimilitudeNormalizedMeasures
import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizerCompact

/-! # A compatible choice of orbital measures at the stabilizing place -/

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
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {k M L B : Type}
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "Gv" => PlaceGroupPoints k G (Sum.inr D.v₁)
local notation "Hv" => PlaceGroupPoints k H (Sum.inr D.v₁)
local notation "P" => placeCompletion k (Sum.inr D.v₁)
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
private local instance : SecondCountableTopology P := finiteCompletion_secondCountableTopology k D.v₁
private local instance : SecondCountableTopology Hv := (H).affinePointsSecondCountableTopology P
private local instance : SecondCountableTopology Gv := (G).affinePointsSecondCountableTopology P

/-- The two families on the actual local groups are defined at all points. Their
centralizer measures agree under geometric comparison on every regular fibre. -/
theorem exists_similitudeStabilizerMeasures :
    ∃ (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id Gv) (Measure.haar : Measure Gv))
      (m' : SimilitudeLocalOrbitalMeasures θ (Measure.haar : Measure Hv)),
      m.Normalized ∧ m'.Normalized ∧
      ∀ g : Gv, IsSimilitudeRegularAt iG D.v₁ false g →
        (∀ x, SimilitudeStablyConjugate g x → SimilitudeOrdinaryMeasureTransport D.v₁ m g x) ∧
        (∀ u, IsSimilitudeStableNorm j τ l g u → SimilitudeNormMeasureTransport j τ l D.v₁ m m' g u) := by
  let : IsSimpleRing B := D.simple
  obtain ⟨w, hw, _⟩ := D.extensionAtStabilizer
  obtain ⟨hG, hC⟩ := finitePlace_similitude_modularCharacter_eq_one
    D.basis D.involution.involution D.v₁
  obtain ⟨hH, hZ⟩ := finitePlace_restrictedSimilitude_modularCharacter_eq_one
    D.basis D.involution.involution D.v₁ D.generator D.cyclic w hw
  have hθ : Continuous θ := (H).continuous_affinePointsTarget P (τ).asIso.hom
  obtain ⟨m, hm⟩ := exists_normalized_similitudeLocalOrbitalMeasures
    (MonoidHom.id Gv) continuous_id hG hC
  obtain ⟨m', hm'⟩ := exists_normalized_similitudeLocalOrbitalMeasures θ hθ hH hZ
  refine ⟨m, m', hm, hm', ?_⟩
  intro g hg
  have h := largestCompact_of_isSimilitudeRegularAt iG D.v₁ hg
  constructor
  · intro x hx
    obtain ⟨e, c, hc, he⟩ := exists_centralizerEquiv_of_similitudeStablyConjugateAt D.v₁ iG hg hx
    exact ⟨e, c, hc, he, hm.map_centralizer hm continuous_id e h⟩
  · intro u hu
    obtain ⟨e, c, hc, he⟩ := exists_centralizerEquiv_of_similitudeStableNormAt D.v₁ iG
      D.generator l D.cyclic hg hu
    exact ⟨e, c, hc, he, hm.map_centralizer hm' hθ e h⟩

end Langlands.BaseChange.Unitary
