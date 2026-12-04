import Langlands.Shimura.Unitary.ClozelFiniteLevelPeriod
import Langlands.Shimura.Unitary.ClozelFixedLevelRestrictionMap
import Langlands.TraceFormula.CanonicalCompactL2Decomposition
import Langlands.TraceFormula.IsotypicTrace.OccurrenceCoefficients

/-! # An irreducible similitude summand with nonzero unitary period -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Shimura.HarrisClozel (IsClosedIrreducible)
open Langlands.TraceFormula Langlands.TraceFormula.IsotypicTrace

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))

set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "T" => Gm (Spec R)
local notation "S" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "scalar" => AdelicGroupPoints.map ℚ (T).toGrp G S
local notation "Sₐ" => AdelicGroupPoints ℚ (T).toGrp
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "Gf" => FiniteAdelicGroupPoints ℚ G
local notation "Γ" => canonicalRationalSubgroup ℚ G
local notation "X" => CanonicalQuotient ℚ G
local notation "Y" => CanonicalQuotient ℚ U
local notation "H" => Lp ℂ 2 (canonicalMeasure ℚ G)
local notation "H₀" => Lp ℂ 2 (canonicalMeasure ℚ U)

variable (hG : IsConnectedReductive D.rationalGroupScheme) [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)]

local notation "π" => canonicalL2RightAction ℚ G centralSplitTorusCharacter.{0} hG

/-- In the canonical compact spectrum, a continuous functional on the subspace
with fixed level and scalar character detects an irreducible summand. -/
theorem exists_clozelSummand_of_fixedScalarFunctional (L : Subgroup Gf)
    (ψ : Sₐ →ₜ* ℂˣ) (ℓ : D.ClozelFixedScalarL2 hG ψ L →L[ℂ] ℂ)
    (z : D.ClozelFixedScalarL2 hG ψ L) (hz : ℓ z ≠ 0) :
    ∃ V : Submodule ℂ H, Langlands.Analysis.IsIrreducibleSubrepresentation π V ∧
      V ≤ D.ClozelScalarL2 hG ψ ∧
      ∃ w : D.ClozelFixedScalarL2 hG ψ L, w.val ∈ V ∧ ℓ w ≠ 0 := by
  obtain ⟨I, hI, hisum, -⟩ := canonicalCompactL2Decomposition hG (inferInstance : CompactSpace X)
  let W (i : I) := (i.val : Submodule ℂ H)
  have hW (i : I) : Langlands.Analysis.IsIrreducibleSubrepresentation π (W i) := by
    obtain ⟨hne, hcl, hinv, hmin⟩ := hI i.val i.property
    exact ⟨hcl, hne, hinv, hmin⟩
  letI (i : I) : CompleteSpace (W i) := (hW i).1.completeSpace_coe
  let p (i : I) := (W i).starProjection
  have hproj (i : I) (g : Gₐ) (v : H) :
      p i (π g v) = π g (p i v) :=
    starProjection_canonicalL2RightAction hG (W i) (hW i).2.2.1 g v
  obtain ⟨hfix, hχ⟩ := (D.mem_clozelFixedScalarL2 hG ψ L z.val).mp z.property
  have hχ' := (D.mem_clozelScalarL2 hG ψ z.val).mp hχ
  have hpχ (i : I) : p i z.val ∈ D.ClozelScalarL2 hG ψ :=
    (D.mem_clozelScalarL2 hG ψ _).mpr (fun s => by rw [← hproj, hχ', map_smul])
  have hpL (i : I) : p i z.val ∈ D.ClozelFixedScalarL2 hG ψ L :=
    (D.mem_clozelFixedScalarL2 hG ψ L _).mpr
      ⟨fun k => by rw [← hproj, hfix], hpχ i⟩
  let w (i : I) : D.ClozelFixedScalarL2 hG ψ L := ⟨p i z.val, hpL i⟩
  have hsum : HasSum w z := by
    have h := hasSum_starProjection_of_isHilbertSum W hisum z.val
    have hind : Topology.IsInducing (D.ClozelFixedScalarL2 hG ψ L).subtypeL :=
      Topology.IsInducing.subtypeVal
    exact (hind.hasSum_iff w z).mp h
  have hℓ := ℓ.hasSum hsum
  obtain ⟨i, hi⟩ : ∃ i, ℓ (w i) ≠ 0 := by
    by_contra! h
    have he : (fun i => ℓ (w i)) = fun _ => 0 := funext h
    rw [he] at hℓ
    exact hz (hℓ.unique (by simp))
  have hwi : (w i).val ∈ W i := (W i).starProjection_apply_mem _
  let V := W i ⊓ D.ClozelScalarL2 hG ψ
  have hVc : IsClosed (V : Set H) := (hW i).1.inter (D.isClosed_clozelScalarL2 hG ψ)
  have hVi (g : Gₐ) (v : H) (hv : v ∈ V) : π g v ∈ V :=
    ⟨(hW i).2.2.1 g v hv.1, D.clozelScalarL2_invariant hG ψ g hv.2⟩
  have hwV : (w i).val ∈ V := ⟨hwi, hpχ i⟩
  have hV : V = W i := by
    rcases (hW i).2.2.2 V inf_le_left hVc hVi with h | h
    · have hzero : (w i).val = 0 := (Submodule.mem_bot ℂ).mp (h ▸ hwV)
      exact (hi (by rw [show w i = 0 from Subtype.ext hzero, map_zero])).elim
    · exact h
  exact ⟨W i, hW i, hV ▸ inf_le_right, w i, hwi, hi⟩

variable (hU : IsConnectedReductive D.rationalUnitaryGroupScheme) [CompactSpace (CanonicalQuotient ℚ D.rationalUnitaryGroupScheme)]
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ) [Module.Finite ℚ A]
  (hD : D.IsDivision) (hpos : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)

local notation "πU" => canonicalL2RightAction ℚ U centralSplitTorusCharacter.{0} hU

include hpos in
/-- A closed irreducible unitary summand determines an irreducible similitude
summand with the normalized scalar character and a nonzero fixed-level period. -/
theorem exists_clozelSimilitudeSummand (T₀ : Subrepresentation πU) (hT₀ : IsClosedIrreducible T₀) :
    ∃ (e : ℕ) (χ : HeckeCharacter ℚ) (L : OpenSubgroup Gf) (V : Submodule ℂ H),
      let ψ := clozelUnitaryScalarCharacterOnPoints χ
      e ≤ 1 ∧
      (∀ t : ℝˣ, χ.onIdeles (RationalIdeleSign.realInclusion t) =
        RationalIdeleSign.complexOfRealUnit t ^ e) ∧
      (∀ x : Ideles ℚ, ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full ℚ x : NNReal) : ℝ) ^ e) ∧
      IsCompact (L : Set Gf) ∧ Langlands.Analysis.IsIrreducibleSubrepresentation π V ∧
      V ≤ D.ClozelScalarL2 hG ψ ∧
      ∃ res : D.ClozelFixedScalarL2 hG ψ L.toSubgroup →L[ℂ] H₀,
        (∀ f, res (D.clozelFixedScalarToL2 hG ψ L.toSubgroup f) =
          D.clozelFixedScalarContinuousRestriction ψ L.toSubgroup hU hD f) ∧
        ∃ (w : D.ClozelFixedScalarL2 hG ψ L.toSubgroup) (v : H₀),
          w.val ∈ V ∧ v ∈ T₀.toSubmodule ∧ inner ℂ v (res w) ≠ 0 := by
  obtain ⟨e, χ, L, f, v, he, hinf, hnorm, hLc, hfL, hfS, hv, hne⟩ :=
    D.exists_clozelFiniteLevelPeriod C hD hpos hU T₀ hT₀
  let ψ := clozelUnitaryScalarCharacterOnPoints χ
  have hψ := norm_clozelUnitaryScalarCharacterOnPoints χ
  have hL : f ∈ D.ClozelFixedScalarContinuous ψ L.toSubgroup := by
    apply (D.mem_clozelFixedScalarContinuous ψ L.toSubgroup f).mpr
    constructor
    · rintro ⟨_, k, hk, rfl⟩
      exact ContinuousMap.ext fun q => hfL ⟨k, hk⟩ q
    · intro s
      exact ContinuousMap.ext fun q => hfS s q
  let f' : D.ClozelFixedScalarContinuous ψ L.toSubgroup := ⟨f, hL⟩
  obtain ⟨res, hres⟩ :=
    D.exists_clozelFixedScalarRestriction hG ψ L.toSubgroup hU hD C hpos L.isOpen hLc hψ
  let ℓ := (innerSL ℂ v).comp res
  let z := D.clozelFixedScalarToL2 hG ψ L.toSubgroup f'
  have hz : ℓ z ≠ 0 := by
    change inner ℂ v (res (D.clozelFixedScalarToL2 hG ψ L.toSubgroup f')) ≠ 0
    rw [hres]
    exact hne
  obtain ⟨V, hV, hVχ, w, hw, hwne⟩ := D.exists_clozelSummand_of_fixedScalarFunctional
    hG L.toSubgroup ψ ℓ z hz
  exact ⟨e, χ, L, V, he, hinf, hnorm, hLc, hV, hVχ, res, hres, w, v, hw, hv, hwne⟩

end Langlands.Shimura.CentralSimpleUnitaryData
