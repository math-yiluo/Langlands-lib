import Langlands.BaseChange.Unitary.SimilitudeSectorPair

/-! # Compatible levels for spectral comparison of isolating tests -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Global Langlands.GroupScheme Langlands.Shimura
open Langlands.Shimura.FiniteUnitary Langlands.Shimura.AlgebraInvolution.SchemeModel
open Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary


open private exists_periodic_sublevel from Langlands.BaseChange.Unitary.SimilitudeTensorRefinement
open private coefficientTwist_iterate from Langlands.BaseChange.Unitary.SimilitudeAdelicClassInvariance

section Refinement
variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Finset (Langlands.Global.FinitePlace k)} (U : SimilitudeTensorLevel k G S)
  {v : Langlands.Global.FinitePlace k}
  {X : Type} [Group X] [TopologicalSpace X]
  (c : X ≃ₜ* PlaceGroupPoints k G (.inr v))

/-- A family of smaller levels with the unretained factors unchanged. -/
structure SimilitudeTensorRefinement where
  level : ∀ w, OpenSubgroup (PlaceGroupPoints k G (.inr w))
  le : ∀ w, level w ≤ U.level w
  away : ∀ w ∉ S, level w = U.level w

namespace SimilitudeTensorRefinement
variable {U} (r : SimilitudeTensorRefinement U)

/-- Keep the Haar measures while imposing the finer levels. -/
def tensorLevel := U.shrink r.level r.le r.away

/-- Reinterpret the same test at the finer levels. -/
def test (f : SimilitudeTensorTest k G U) : SimilitudeTensorTest k G r.tensorLevel where
  arch := f.arch
  atFinite := f.atFinite
  global := f.global
  biLevel w x y := f.biLevel w ⟨_, r.le w x.property⟩ ⟨_, r.le w y.property⟩
  unitAway w hw := by
    change ∀ x, f.atFinite w x = (r.level w : Set _).indicator 1 x
    rw [r.away w hw]
    exact f.unitAway w hw
  tensor x := by
    have he (w) (hw : w ∉ S) : r.tensorLevel.level w = U.level w := r.away w hw
    have hs : {y : AdelicGroupPoints k G | ∀ w ∉ S, AdelicGroupPoints.atPlace k G (.inr w) y ∈ r.tensorLevel.level w} =
        {y : AdelicGroupPoints k G | ∀ w ∉ S, AdelicGroupPoints.atPlace k G (.inr w) y ∈ U.level w} := by
      ext y
      exact forall_congr' fun w => forall_congr' fun hw => by rw [he w hw]
    rw [hs]
    exact f.tensor x
  archConvolutions := f.archConvolutions

variable (U)
theorem exists_stable (hv : v ∈ S) (K : OpenSubgroup X) (τ : Aut G)
    (l : ℕ) (hl : 0 < l) (hp : τ ^ l = 1)
    (ht : ∀ w, (U.level w).toSubgroup.map
      (G.affinePointsTarget τ.asIso.hom (placeCompletion k (.inr w))) = (U.level w).toSubgroup) :
    ∃ r : SimilitudeTensorRefinement U,
      SimilitudeTensorTest.RespectsLevel c r.tensorLevel K.toSubgroup ∧
      ∀ w, (r.level w).toSubgroup.map
        (G.affinePointsTarget τ.asIso.hom (placeCompletion k (.inr w))) = (r.level w).toSubgroup := by
  classical
  let θ := G.affinePointsTarget τ.asIso.hom (placeCompletion k (.inr v))
  have hθ (x) : θ^[l] x = x := by
    unfold θ
    rw [coefficientTwist_iterate, hp]
    change x ≫ 𝟙 G.X = x
    exact Category.comp_id _
  let P := K.comap c.symm.toMonoidHom c.symm.continuous
  obtain ⟨J, hJ, hstable⟩ := exists_periodic_sublevel θ (G.continuous_affinePointsTarget _ _)
    l hl hθ (U.level v ⊓ P)
  let r : SimilitudeTensorRefinement U := {
    level := Function.update U.level v J
    le := by
      intro w
      by_cases hw : w = v
      · subst w; rw [Function.update_self]; exact hJ.trans inf_le_left
      · rw [Function.update_of_ne hw]
    away := fun w hw => Function.update_of_ne (show w ≠ v from fun h => hw (h ▸ hv)) _ _ }
  refine ⟨r, ?_, ?_⟩
  · intro x hx
    change x ∈ Function.update U.level v J v at hx
    rw [Function.update_self] at hx
    exact (hJ hx).2
  · intro w
    dsimp only [r]
    by_cases hw : w = v
    · subst w; rw [Function.update_self]; exact hstable
    · rw [Function.update_of_ne hw]; exact ht w

end SimilitudeTensorRefinement
end Refinement
variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  {D : SimilitudeStableBaseChangeGlobalDatum k M L B n l}
  {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [NeZero n]
  {E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n} (C : SimilitudeRealizationCharts D E)

local notation "G₀" => globalSimilitudeGroup D.basis D.involution.involution
local notation "G₁" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "τ₀" => unitGaloisAut k L G₀ D.generator
private local instance : IsAffine (G₁).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G₀
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G₀).X
private local instance : LocallyOfFiniteType (G₁).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L G₀
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L G₀
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L G₀).X

open scoped Classical CompactlySupported
open Langlands.Global.AdelicGroupPoints
local notation "R" => C.comparison D E
attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

namespace SimilitudeIsolatingTests
variable {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
  (A : SimilitudeIsolatingTests D g)

/-- Change the levels without altering any of the test functions or orbital measures. -/
def refineLevels (r : SimilitudeTensorRefinement A.U) (s : SimilitudeTensorRefinement A.W)
    (hs : ∀ v, (s.level v).toSubgroup.map
      ((G₁).affinePointsTarget (τ₀).asIso.hom (placeCompletion k (.inr v))) = (s.level v).toSubgroup) :
    SimilitudeIsolatingTests D g where
  d := A.d
  d' := A.d'
  σ := A.σ
  diagonal := A.diagonal
  S := A.S
  U := r.tensorLevel
  W := s.tensorLevel
  f := r.test A.f
  φ := s.test A.φ
  finiteMatch := ⟨A.finiteMatch.retained, hs, A.finiteMatch.baseMeasures,
    A.finiteMatch.twistedMeasures, A.finiteMatch.matching, A.finiteMatch.cutoff⟩
  charts := A.charts
  archMatch := A.archMatch
  ordinarySupport := A.ordinarySupport
  twistedSupport := A.twistedSupport
  realNonzero := A.realNonzero
  finiteNonzero := A.finiteNonzero

open SimilitudeTensorTest

theorem exists_sectorLevels (JF : CompactOpenLevel E.base.G) (JL : CompactOpenLevel E.upper.G) :
    ∃ (r : SimilitudeTensorRefinement A.U) (s : SimilitudeTensorRefinement A.W),
      RespectsLevel (R).base r.tensorLevel JF.subgroup ∧
      RespectsLevel (R).upper s.tensorLevel JL.subgroup ∧
      ∀ v, (s.level v).toSubgroup.map
        ((G₁).affinePointsTarget (τ₀).asIso.hom (placeCompletion k (.inr v))) = (s.level v).toSubgroup := by
  have hv := A.finiteMatch.retained.1
  obtain ⟨r, hr, _⟩ := SimilitudeTensorRefinement.exists_stable A.U (R).base hv JF.openSubgroup
    1 1 Nat.one_pos (one_pow _) (by
      intro v
      change (A.U.level v).toSubgroup.map (MonoidHom.id _) = _
      exact Subgroup.map_id _)
  have hτ : τ₀ ^ l = 1 := by
    rw [← unitGaloisAutHom_apply, ← map_pow, D.cyclic.pow_eq_one, map_one]
  obtain ⟨s, hs, ht⟩ := SimilitudeTensorRefinement.exists_stable A.W (R).upper hv JL.openSubgroup
    τ₀ l D.cyclic.pos hτ A.finiteMatch.generatorLevel
  exact ⟨r, s, hr, hs, ht⟩

end SimilitudeIsolatingTests
end Langlands.BaseChange.Unitary
