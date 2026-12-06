import Langlands.Cohomology.OrbitScalarComparison
import Langlands.Shimura.Unitary.HarrisBallGroupCohomologyBaseChange
import Langlands.Shimura.Unitary.HarrisNormalizedLevelSections

/-! # Cohomology of sections at a normalized Harris level -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open _root_.CategoryTheory groupCohomology Langlands.Cohomology

section GroupEquiv

variable {K L G H : Type} [Field K] [Field L] [Algebra K L] [Group G] [Group H]

private def cohomologyResIso (e : H ≃* G) (A : Rep K G) (q : ℕ) :
    groupCohomology A q ≅ groupCohomology (Rep.res e.toMonoidHom A) q :=
  groupCohomology.mapIso e.symm (LinearEquiv.refl K A) (by
    intro g
    apply LinearMap.ext
    intro x
    change A.ρ g x = A.ρ (e (e.symm g)) x
    rw [e.apply_symm_apply]) q

private theorem scalarComparison_resIso (e : H ≃* G) (A : Rep K G) (q : ℕ) :
    Function.Bijective
        (groupCohomologyScalarComparison ((repExtendScalarsUnit K L H).app (Rep.res e.toMonoidHom A)) q) ↔
      Function.Bijective
        (groupCohomologyScalarComparison ((repExtendScalarsUnit K L G).app A) q) := by
  let eK := cohomologyResIso e A q
  let eL := cohomologyResIso e ((repExtendScalars K L G).obj A) q
  let t := eK.toLinearEquiv.baseChange K L _ _
  let f := (repExtendScalarsUnit K L G).app A
  let f' := (repExtendScalarsUnit K L H).app (Rep.res e.toMonoidHom A)
  have h : eL.hom.hom ∘ₗ groupCohomologyScalarComparison f q =
      groupCohomologyScalarComparison f' q ∘ₗ t.toLinearMap :=
    groupCohomologyScalarComparison_map e.toMonoidHom f f' (𝟙 _) (𝟙 _) rfl q
  constructor
  · intro hf
    have hh := hf.comp t.bijective
    change Function.Bijective (groupCohomologyScalarComparison f' q ∘ₗ t.toLinearMap) at hh
    rw [← h] at hh
    exact (eL.toLinearEquiv.bijective.of_comp_iff' _).mp hh
  · intro hf
    have hh := eL.toLinearEquiv.bijective.comp hf
    change Function.Bijective (eL.hom.hom ∘ₗ groupCohomologyScalarComparison f q) at hh
    rw [h] at hh
    exact (t.bijective.of_comp_iff _).mp hh

end GroupEquiv

open NumberField _root_.Algebra KottwitzReal Langlands.QuotientIntegration

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gℚ" => (σ).similitudes
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "G₁" => normOne σ

variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K]

/-- The diagonal section representation with values in `P` at normalized level `U`. -/
abbrev normalizedLevelSections (U : CompactOpenLevel Gf) (P : Rep K Gℚ) : Rep K Gℚ :=
  (OrbitLinearTransport.constant (S := D.NormalizedLevelSet U) P.ρ).sections

include C in
private theorem scalarComparison_chart (hD : D.IsDivision) (U : CompactOpenLevel Gf)
    (x : G₁ × Gf) (P : Rep K Gℚ) (q : ℕ) :
    let H := MulAction.stabilizer Gℚ (D.normalizedLevelPoint U x)
    let Q := Rep.res H.subtype P
    Function.Bijective (groupCohomologyScalarComparison ((repExtendScalarsUnit K L H).app Q) q) ∧
      (Module.Finite K P → Module.Finite K (groupCohomology Q q)) := by
  dsimp only
  rw [D.stabilizer_normalizedLevelPoint C U x]
  have hn := C.rank_gt_one
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  classical
  let : Fintype (E →+* ℝ) := Fintype.ofFinite _
  let : Module.Finite ℚ A := D.finite_rat
  let t := C.realSimilitudesHomeomorph x.1.val
  let Δ := D.chartUnitaryLattice C U t x.2
  let : DiscreteTopology Δ := D.discreteTopology_chartUnitaryLattice C U t x.2
  let : CompactSpace (LeftQuotient Δ) := D.compactSpace_chartUnitaryLattice C hD U x.1 x.2
  let Q := Rep.res (D.rationalChartSubgroup U x.2).subtype P
  let e : Δ ≃* D.rationalChartSubgroup U x.2 :=
    (MonoidHom.ofInjective (D.chartUnitaryMap_injective C U t x.2)).symm
  have h := harrisBallGroupCohomologyBaseChange K L Δ (Rep.res e.toMonoidHom Q) q
  refine ⟨(scalarComparison_resIso e Q q).mp h.1, fun hP => ?_⟩
  let : Module.Finite K (groupCohomology (Rep.res e.toMonoidHom Q) q) := h.2 hP
  let f := (cohomologyResIso e Q q).toLinearEquiv
  exact Module.Finite.of_injective f.toLinearMap f.injective

include C in
/-- For a division datum, normalized section cohomology commutes with the pointwise
scalar comparison and is finite-dimensional for finite-dimensional coefficients. -/
theorem normalizedLevelSections_scalarComparison (hD : D.IsDivision) (U : CompactOpenLevel Gf)
    (P : Rep K Gℚ) (q : ℕ) :
    Function.Bijective (OrbitLinearTransport.sectionsScalarComparison L (D.NormalizedLevelSet U) P q) ∧
      (Module.Finite K P → Module.Finite K (groupCohomology (D.normalizedLevelSections U P) q)) := by
  let : Finite (D.NormalizedChartIndex U) := D.finite_normalizedChartIndex C hD U
  let a (i : D.NormalizedChartIndex U) := D.normalizedLevelPoint U i.out
  refine ⟨OrbitLinearTransport.sectionsScalarComparison_bijective L _ P a
    (D.normalizedLevelPoint_cover U) (D.normalizedLevelPoint_separate U) q (fun i => ?_),
    fun hP => ?_⟩
  · exact (D.scalarComparison_chart C hD U i.out P q).1
  · let : ∀ j, Module.Finite K (groupCohomology
        ((OrbitLinearTransport.constant (S := D.NormalizedLevelSet U) P.ρ).fiber (a j)) q) :=
      fun i => (D.scalarComparison_chart (L := L) C hD U i.out P q).2 hP
    exact OrbitLinearTransport.finite_sectionsCohomology _ P a
      (D.normalizedLevelPoint_cover U) (D.normalizedLevelPoint_separate U) q

end Langlands.Shimura.CentralSimpleUnitaryData
