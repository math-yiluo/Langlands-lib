import Langlands.BaseChange.Unitary.SimilitudeCofiniteUnits
import Langlands.BaseChange.Unitary.SimilitudeRestrictedIntegralVariables

/-! # Reduction of isolation to sums of integral indicators -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Topology
open _root_.Algebra
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.BaseChange.Unitary
variable {k M L B : Type}
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "Gsim" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "j" => AffineWeil.unit k L Gsim
local notation "τ" => unitGaloisAut k L Gsim D.generator
private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L Gsim
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L Gsim).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L Gsim
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L Gsim
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L Gsim).X
local notation "V" => Langlands.Global.FinitePlace k
local notation "gAt[" v ", " g "]" => atPlace k Gsim (.inr v) (rational k Gsim g)
local notation "twistAt[" v "]" =>
  GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k (.inr v))

private local instance : DecidableEq V := Classical.decEq _
set_option Elab.async false
local notation "X[" v "]" => PlaceGroupPoints k Gsim (Sum.inr v)
local notation "Y[" v "]" => PlaceGroupPoints k H (Sum.inr v)
private local instance (v : V) : IsTopologicalGroup Y[v] :=
  (H).affinePointsIsTopologicalGroup (placeCompletion k (.inr v))
private local instance (v : V) : LocallyCompactSpace Y[v] :=
  (H).affinePointsLocallyCompactSpace (placeCompletion k (.inr v))
private local instance (v : V) : T2Space Y[v] :=
  (H).affinePointsT2Space (placeCompletion k (.inr v))

open Filter

private def compactLevel {X : Type} [Group X] [TopologicalSpace X]
    (K : OpenSubgroup X) (hc : IsCompact (K : Set X)) : TopologicalSpace.PositiveCompacts X where
  carrier := K
  isCompact' := hc
  interior_nonempty' := by
    rw [K.isOpen.interior_eq]
    exact ⟨1, K.one_mem⟩

local notation "K[" v "]" => similitudeDefaultLevel (G := Gsim) v
local notation "J[" v "]" => similitudeDefaultLevel (G := H) v

/-- The normalized pair of indicators at the projected compact open levels. -/
def similitudeDefaultComponent (v : V) : SimilitudeFiniteComponent D v where
  baseMeasure := Measure.haarMeasure (compactLevel K[v] (isCompact_similitudeDefaultLevel v))
  upperMeasure := Measure.haarMeasure (compactLevel J[v] (isCompact_similitudeDefaultLevel v))
  haar := inferInstance
  haar' := inferInstance
  f := Hecke.TestFunction.subgroupIndicator K[v] (isCompact_similitudeDefaultLevel v)
  φ := Hecke.TestFunction.subgroupIndicator J[v] (isCompact_similitudeDefaultLevel v)

theorem similitudeDefaultComponent_unit (v : V) :
    (similitudeDefaultComponent D v).IsUnitPair D v K[v] J[v] :=
  ⟨Measure.haarMeasure_self, Measure.haarMeasure_self, fun _ => rfl, fun _ => rfl⟩

variable {d : ℕ} (a : Module.Basis (Fin d) k L)
local notation "Xint[" v "]" => similitudeIntegralVariables D.basis D.involution.involution v
local notation "Yint[" v "]" =>
  similitudeRestrictedIntegralVariables D.basis D.involution.involution a v

/-- Unit matching on the product levels reduces to an identity of sums in
integral coordinates with any compatible normalized orbital data. -/
theorem nonempty_similitudeCofiniteUnits_of_integralSums
    (hs : ∀ᶠ v : V in cofinite, ∀ (mu : Measure X[v]) (nu : Measure Y[v])
      (A : SimilitudeFiniteOrbitalData D v mu nu), mu Xint[v] = 1 → nu Yint[v] = 1 →
      ∀ g : X[v], IsSimilitudeRegularAt iG v false g →
      ∀ (r : SimilitudeFibreRepresentatives (MonoidHom.id _) (SimilitudeStablyConjugate g))
        (s : SimilitudeFibreRepresentatives twistAt[v] (IsSimilitudeStableNorm j τ l g)),
        (∑ i, A.m.value ((Xint[v]).indicator (fun _ => (1 : ℂ))) (r.point i)) =
          ∑ i, A.m'.value ((Yint[v]).indicator (fun _ => (1 : ℂ))) (s.point i)) :
    Nonempty (SimilitudeCofiniteUnits D) := by
  refine ⟨⟨fun v => K[v], fun v => J[v], fun v => isCompact_similitudeDefaultLevel v,
    fun v => isCompact_similitudeDefaultLevel v, isCompact_similitudeDefaultProduct,
    isCompact_similitudeDefaultProduct, isOpen_similitudeDefaultProduct,
    isOpen_similitudeDefaultProduct, ?_⟩⟩
  filter_upwards [hs, eventually_similitudeIntegralVariables D.basis D.involution.involution,
    eventually_similitudeRestrictedIntegralVariables D.basis D.involution.involution a]
    with v hv hk hj
  let P := similitudeDefaultComponent D v
  have hu := similitudeDefaultComponent_unit D v
  obtain ⟨A⟩ := nonempty_similitudeFiniteOrbitalData D v P.baseMeasure P.upperMeasure P.haar P.haar'
  refine ⟨P, hu, A.m, A.m', ?_⟩
  intro g hg
  obtain ⟨ho, ht, r, s, _⟩ := A.match_prescribed D v P.f P.φ g hg
  refine ⟨ho, ht, r, s, fun _ => ?_, fun h => by contradiction⟩
  have hf : ⇑P.f = (Xint[v]).indicator (fun _ => (1 : ℂ)) := by
    rw [← hk]
    exact funext hu.2.2.1
  have hφ : ⇑P.φ = (Yint[v]).indicator (fun _ => (1 : ℂ)) := by
    rw [← hj]
    exact funext hu.2.2.2
  rw [hf, hφ]
  exact hv _ _ A (hk ▸ hu.1) (hj ▸ hu.2.1) g hg r s

end Langlands.BaseChange.Unitary
