import Langlands.Representation.Exponents.TemperedLatticeDecay
import Langlands.Representation.Exponents.ArbitraryParabolicCasselmanProof
import Langlands.Covering.KazhdanPatterson.KPTemperedCartan

/-! # The normalized Jacquet cone condition implies analytic temperedness
in the presence of a unitary central character. -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal BigOperators
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.BruhatTits.Cartan
open Langlands.BruhatTits.SpecialCompact Langlands.Plancherel.RenardCartan
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Aubert.General.RepresentedParabolic

open RationalPointFamily

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance analyticSufficiencyPointTopology : TopologicalSpace (rationalPoints G) := pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  [MeasurableSpace (rationalPoints G ⧸ Subgroup.center (rationalPoints G))]
  [BorelSpace (rationalPoints G ⧸ Subgroup.center (rationalPoints G))]

set_option maxHeartbeats 1800000 in
/-- A unitary central character and the closed cone condition imply the
`L^(2+ε)` bounds on the quotient by the full center for any Haar measure. -/
theorem tempered_of_isNormalizedExponentTempered (hG : IsConnectedReductive G)
    (A : SmoothRep.{0,u,v} ℂ (rationalPoints G)) (hcone : IsNormalizedExponentTempered hG A)
    (c : UnitaryCentralCharacter A.representation)
    (measure : Measure (rationalPoints G ⧸ Subgroup.center (rationalPoints G)))
    [measure.IsHaarMeasure] : IsTemperedModCenter A.representation measure := by
  classical
  have := hG.smooth
  have := hG.isSeparated
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : T2Space (rationalPoints G) := rationalPoint_t2Space k G
  obtain ⟨S, i, ν, hi, hν⟩ := exists_maximalSplitTorus_genericCocharacter hG
  have hU := fun J => isClosed_unipotent_of_isNonarchimedeanLocalField i ν J
  have hjoint := jointSpecialCompactBasisExistence_of_availability_and_basis
    bruhatTitsAvailability.{u} availableSimultaneousStandardBasis
  let : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
  have hfinite := hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν
  let : Fintype (SimpleRoot i ν) := hfinite.fintype
  obtain ⟨D, x, Z, j, s, _, _, hsj, h, _, hsc, _, _, _, _, hcompat, hbasis⟩ :=
    hjoint k G hG S i hi ν hν
  obtain ⟨F₀, hF₀⟩ := exists_isFiniteLatticeTransversal D x ν hcompat
  obtain ⟨gen, hgenpos, hgenzero, T, hT, hcover, _⟩ :=
    rationalFiniteChamberCartanCover k G hG S i hi ν hν standardCocharacter
      D x Z j s h hsj hsc hcompat F₀ hF₀
  let J : SimpleRoot i ν → Finset (SimpleRoot i ν) := fun a => Finset.univ.erase a
  have hzero : ∀ a β, β ∈ J a → simpleRootPairing i ν β (gen a) = 0 := by
    intro a β hβ
    exact hgenzero a β (Finset.mem_erase.mp hβ).1
  have hpos : ∀ a β, β ∉ J a → 0 < simpleRootPairing i ν β (gen a) := by
    intro a β hβ
    have hβa : β = a := by simpa [J] using hβ
    subst β
    exact hgenpos a
  have hout : ∀ a, ∃ β, β ∉ J a := fun a => ⟨a, by simp [J]⟩
  have hcentral : ∀ a, ∃ z : Subgroup.center (levi i ν (J a)),
      ((z : levi i ν (J a)) : rationalPoints G) = uniformizerPowers i (.ofAdd (gen a)) := by
    intro a
    let m : levi i ν (J a) := ⟨_, uniformizerPowers_mem_levi i ν (J a) (gen a)⟩
    refine ⟨⟨m, Subgroup.mem_center_iff.mpr ?_⟩, rfl⟩
    intro y
    apply Subtype.ext
    exact commute_uniformizerPowers i ν hfinite (J a)
      (standardCocharacter k G hG S i hi ν hν _ (rootSet_subset i ν (J a))).1
      (gen a) (hzero a) y y.2
  choose z hz using hcentral
  let K : OpenSubgroup (RationalPoint k G.X) :=
    ⟨D.specialCompactSubgroup x, hsc.2.1.2.1⟩
  have hK : IsCompact (K : Set (RationalPoint k G.X)) := hsc.2.1.1
  let w (a : SimpleRoot i ν) : ℝ :=
    ((HaarModulus.closedRestrictCharacter (unipotent i ν (J a)) (hU (J a))
      (levi i ν (J a)) (levi_le_normalizer i ν (J a))
      (z a : levi i ν (J a)) : ℝ≥0) : ℝ)⁻¹
  have hw : ∀ a, 0 ≤ w a := by intro a; dsimp [w]; positivity
  obtain ⟨Cvol, hCvol, hvol⟩ := rationalLatticeQuotientVolume
    k G hG S i hi ν hν standardCocharacter hU (D.specialCompactSubgroup x) hbasis
      (SimpleRoot i ν) J gen hzero (fun a β hβ => (hpos a β hβ).le)
      z hz K hK T hT measure
  refine ⟨hcone.1, c, ?_⟩
  intro φ v ε hε
  let t := 1 + ε / 2
  have ht : 1 < t := by unfold t; linarith
  rw [show 2 + ε = 2 * t by unfold t; ring]
  refine KazhdanPatterson.cartanLatticeMemLp A t (zero_lt_one.trans ht)
    (fun n => uniformizerPowers i (.ofAdd (∑ a, n a • gen a))) w hw
    K.toSubgroup T hT hcover c measure ⟨Cvol, hCvol.le, fun n g hg => (hvol n g hg).2⟩ ?_ φ v
  intro ψ u
  obtain ⟨r, hr, C, hC, hbound⟩ := compactTranslateLatticeBound (rationalPoints G) A
    A.representation A.isSmooth (SimpleRoot i ν)
    (fun n => uniformizerPowers i (.ofAdd (∑ a, n a • gen a))) (fun a => w a ^ t⁻¹)
    (temperedLatticeCoefficientDecay hG i hi ν hν hU A hcone (D.specialCompactSubgroup x)
      hbasis (SimpleRoot i ν) J gen hzero hpos hout z hz t ht)
    (K : Set (rationalPoints G)) K T hK hK hT ψ u
  exact ⟨r, fun a => ⟨(hr a).1.le, (hr a).2⟩, C, hC.le, hbound⟩

end Langlands.Aubert.General.RepresentedParabolic
