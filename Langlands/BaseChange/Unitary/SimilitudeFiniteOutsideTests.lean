import Langlands.BaseChange.Unitary.SimilitudeOutsideTests
import Langlands.BaseChange.Unitary.SimilitudePositiveRealMatch
import Langlands.BaseChange.Unitary.SimilitudeArchimedeanChartsAtLevels

/-! # Constructing isolating tensor tests from finite components -/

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
local notation "Gv" => PlaceGroupPoints k Gsim (Sum.inr D.v₁)
local notation "Hv" => PlaceGroupPoints k H (Sum.inr D.v₁)
local notation "P" => placeCompletion k (Sum.inr D.v₁)
private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L Gsim
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L Gsim).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L Gsim
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L Gsim
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L Gsim).X
private local instance : IsTopologicalGroup Hv := (H).affinePointsIsTopologicalGroup P
private local instance : LocallyCompactSpace Hv := (H).affinePointsLocallyCompactSpace P
private local instance : T2Space Hv := (H).affinePointsT2Space P

local notation "V" => Langlands.Global.FinitePlace k
local notation "gAt[" v ", " g "]" => atPlace k Gsim (.inr v) (rational k Gsim g)
local notation "twistAt[" v "]" =>
  GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k (.inr v))

private local instance : DecidableEq V := Classical.decEq _

/-- Local data away from the stabilizing place. Only unit conditions are
imposed on the levels of invariance of the functions outside the retained set. -/
structure SimilitudeFiniteOutsideTests (g : RationalGroupPoints k Gsim) where
  S : Finset V
  retained : D.v₀ ∈ S ∧ D.v₁ ∈ S ∧ D.vD ∈ S
  U : SimilitudeTensorLevel k Gsim S
  W : SimilitudeTensorLevel k H S
  haar : U.localMeasure D.v₁ = Measure.haar
  haar' : W.localMeasure D.v₁ = Measure.haar
  stable : ∀ v ∉ S, (W.level v).toSubgroup.map twistAt[v] = (W.level v).toSubgroup
  b : ∀ v, SchwartzBruhat (PlaceGroupPoints k Gsim (.inr v))
  b' : ∀ v, SchwartzBruhat (PlaceGroupPoints k H (.inr v))
  unit : ∀ v ∉ S, ∀ z, b v z = (U.level v : Set _).indicator (fun _ => (1 : ℂ)) z
  unit' : ∀ v ∉ S, ∀ z, b' v z = (W.level v : Set _).indicator (fun _ => (1 : ℂ)) z
  outside : ∀ v, v ≠ D.v₁ →
    ∃ (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) (U.localMeasure v))
      (m' : SimilitudeLocalOrbitalMeasures twistAt[v] (W.localMeasure v)),
      SimilitudeLocalTestsMatch iG j τ l v m m' false (b v) (b' v) (decide (v ≠ D.v₀)) ∧
      (v ≠ D.v₀ → ∀ r : SimilitudeFibreRepresentatives (MonoidHom.id _)
        (SimilitudeStablyConjugate gAt[v, g]), (∑ z, m.value (b v) (r.point z)) ≠ 0)

/-- Supply the real tests after refining the retained levels. This construction
uses only the given finite components and retains their ambient measures. -/
theorem SimilitudeFiniteOutsideTests.exists_outside (g : RationalGroupPoints k Gsim)
    (A : SimilitudeFiniteOutsideTests D g) :
    ∃ T : SimilitudeOutsideTests D g, T.U.localMeasure = A.U.localMeasure ∧
      T.W.localMeasure = A.W.localMeasure ∧ T.f.atFinite = A.b ∧ T.φ.atFinite = A.b' := by
  have hτ : τ ^ l = 1 := by
    rw [← unitGaloisAutHom_apply, ← map_pow, D.cyclic.pow_eq_one, map_one]
  obtain ⟨J, hJ, he, _, f, _, hb⟩ := similitudeRefinedTensor A.U (fun _ => MonoidHom.id _)
    0 A.b (fun _ => continuous_id) 1 Nat.one_pos (fun _ _ => rfl) (fun _ _ => Subgroup.map_id _)
    ⟨0, 0, 0, fun x => by simp⟩ A.unit
  obtain ⟨K, hK, he', hstable, φ, _, hb'⟩ := similitudeRefinedTensor_of_aut A.W 0 A.b'
    τ l D.cyclic.pos hτ A.stable ⟨0, 0, 0, fun x => by simp⟩ A.unit'
  obtain ⟨a, ha, ha'⟩ := similitudeArchimedeanChartsAtLevels D A.S
    (A.U.shrink J hJ he) (A.W.shrink K hK he')
  obtain ⟨f', φ', hf, hφ, hmatch, hp⟩ := exists_similitudePositiveRealMatch D a ha ha' f φ
    (infinite k Gsim (rational k Gsim g))
  have : Nontrivial B := nontrivial_of_ne _ _
    (D.basis.ne_zero ⟨0, by have := D.rank_pos; positivity⟩)
  let : IsClosedImmersion (iG).hom.hom.left :=
    Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus_isClosedSubgroup
      D.basis D.involution.involution
  refine ⟨⟨A.S, A.retained, A.U.shrink J hJ he, A.W.shrink K hK he',
    A.haar, A.haar', fun v _ => hstable v,
    f', φ', a, hmatch, fun m => hp.value_ne_zero m, ?_⟩, rfl, rfl, hf.trans hb, hφ.trans hb'⟩
  intro v hv
  obtain ⟨m, m', hm, hn⟩ := A.outside v hv
  refine ⟨m, m', ?_, ?_⟩
  · rw [hf, hφ, hb, hb']
    exact hm
  · intro h r
    unfold similitudeFiniteStableFactor
    rw [hf, hb]
    exact hn h r

/-- Finite data and an adelic norm lift suffice for isolation. The tests and
measures at the prescribed place remain exactly those of the finite data. -/
theorem SimilitudeFiniteOutsideTests.exists_isolating (g : RationalGroupPoints k Gsim)
    (A : SimilitudeFiniteOutsideTests D g)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k Gsim g))
    (y : AdelicGroupPoints k H) (hy : IsSimilitudeAdelicNormClass j τ l g y) :
    ∃ T : SimilitudeIsolatingTests D g,
      T.U.localMeasure = A.U.localMeasure ∧ T.W.localMeasure = A.W.localMeasure ∧
      T.f.atFinite D.v₀ = A.b D.v₀ ∧ T.φ.atFinite D.v₀ = A.b' D.v₀ := by
  obtain ⟨B₀, hu, hw, hf, hφ⟩ := A.exists_outside D g
  obtain ⟨C, hu', hw', _, _, hb⟩ := B₀.exists_isolating D g hg _ (hy.2 D.v₁)
  obtain ⟨h, h'⟩ := hb D.v₀ D.stabilizer_ne.symm
  exact ⟨C, hu'.trans hu, hw'.trans hw, by rw [h, hf], by rw [h', hφ]⟩

end Langlands.BaseChange.Unitary
