import Langlands.BaseChange.Unitary.SimilitudeRationalUnitSum
import Langlands.BaseChange.Unitary.SimilitudeTraceNormalizations
import Langlands.BaseChange.Unitary.SimilitudeUnitOutside
import Langlands.BaseChange.Unitary.SimilitudeProductLevels

/-! # Isolating tests from unit matching almost everywhere -/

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

/-- Compact open product levels with matching normalized indicators
at almost every finite place. -/
structure SimilitudeCofiniteUnits where
  K : ∀ v, OpenSubgroup X[v]
  J : ∀ v, OpenSubgroup Y[v]
  compact : ∀ v, IsCompact (K v : Set X[v])
  compact' : ∀ v, IsCompact (J v : Set Y[v])
  compactProduct : IsCompact {x | ∀ v, finiteTensorProjection k Gsim v x ∈ K v}
  compactProduct' : IsCompact {x | ∀ v, finiteTensorProjection k H v x ∈ J v}
  openProduct : IsOpen {x | ∀ v, finiteTensorProjection k Gsim v x ∈ K v}
  openProduct' : IsOpen {x | ∀ v, finiteTensorProjection k H v x ∈ J v}
  unit : ∀ᶠ v in cofinite, ∃ A : SimilitudeFiniteComponent D v,
    A.IsUnitPair D v (K v) (J v) ∧
    ∃ (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) A.baseMeasure)
      (m' : SimilitudeLocalOrbitalMeasures twistAt[v] A.upperMeasure),
      SimilitudeLocalTestsMatch iG j τ l v m m' false A.f A.φ

/-- Enlarge the exceptional set so that the upper levels are invariant and
all the ordinary stable sums at the rational point are nonzero outside it. -/
theorem SimilitudeCofiniteUnits.unitOutside (U : SimilitudeCofiniteUnits D)
    (g : RationalGroupPoints k Gsim) : Nonempty (SimilitudeUnitOutside D g) := by
  have hs := eventually_map_similitudeProductLevel (G := H) U.J U.openProduct'
    U.compactProduct' τ
  have hg := eventually_mem_similitudeProductLevel (G := Gsim) U.K U.openProduct
    (isCompact_singleton (x := rational k Gsim g))
  have he := hs.and (hg.and U.unit)
  have hb := eventually_cofinite.mp he
  let S := insert D.v₀ (insert D.v₁ (insert D.vD hb.toFinset))
  have good (v : V) (hv : v ∉ S) := by
    have h : v ∉ hb.toFinset := fun h => hv
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
    exact not_not.mp (mt hb.mem_toFinset.mpr h)
  refine ⟨⟨S, by simp [S], U.K, U.J, U.compact, U.compact', U.compactProduct,
    U.compactProduct', U.openProduct, U.openProduct', fun v hv => (good v hv).1, ?_⟩⟩
  intro v hv
  obtain ⟨hmem, A, ha, m, m', hm⟩ := (good v hv).2
  refine ⟨A, ha, m, m', ?_, fun _ a => ?_⟩
  · have h₀ : v ≠ D.v₀ := fun h => hv (by simp [S, h])
    rw [decide_eq_true h₀]
    exact hm
  · obtain ⟨c, hc, heq⟩ := (similitudeBaseTraceNormalization D).unitSum_pos g v (U.K v)
      (U.compact v) (hmem _ rfl) m a
    rw [funext ha.2.2.1, heq]
    exact_mod_cast hc.ne'

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [NeZero n]
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

/-- Almost-everywhere unit matching suffices for the isolating test construction. -/
theorem similitudeIsolatingTestsExist_of_cofiniteUnits [IsTotallyReal L]
    (C : SimilitudeRealizationCharts D E) (U : SimilitudeCofiniteUnits D) :
    SimilitudeIsolatingTestsExist D E C :=
  similitudeIsolatingTestsExist_of_unitOutside D E C fun g _ _ _ _ => U.unitOutside D g

end Langlands.BaseChange.Unitary
