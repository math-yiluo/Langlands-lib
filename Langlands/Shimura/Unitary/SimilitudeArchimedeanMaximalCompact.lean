import Langlands.Shimura.Unitary.HarrisUnitaryMaximalCompact
import Langlands.Shimura.Unitary.SimilitudeStabilizerChart
import Langlands.Shimura.Unitary.HarrisRealMultiplierPositive
import Langlands.Shimura.Unitary.HarrisNormOneCompactQuotient
import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints
import Langlands.Global.AdelicMaximalCompactFactors
import Langlands.Global.AdelicIwasawaProof
import Langlands.GroupScheme.Rational.IdentityParabolic

/-! # The compact part of Kottwitz's `K_∞` is maximal compact

Let `D` be central simple algebra data with Harris signature charts `C`. The compact part of
Kottwitz's `K_∞ = D.archimedeanCentralizer C` is `D.archimedeanCompact C`, the elements of `K_∞`
with multiplier one. Under Harris's rank alternative (`3 ≤ n` or a real place other than the
distinguished one), which makes every multiplier of `GG(ℝ)` positive, it is a maximal compact
subgroup of `GG(ℝ)` (`archimedeanCompact_isMaximalCompact`). Consequently the adelic group
`GG(𝔸)` has a maximal compact subgroup whose archimedean factor is this compact part
(`exists_maximalCompact_archimedeanCompact`).

See `SimilitudeArchimedeanMaximalCompact.md`.
-/

noncomputable section

open scoped Classical TensorProduct CategoryTheory.MonObj
open NumberField CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- **The real matrix chart** `GG(ℝ) ≃ HarrisRealGroup`, `C.realSimilitudesEquiv` for the basis
`D.totallyRealBasis`, as an isomorphism of topological groups. -/
def realChartHomeomorph :
    D.rationalInvolution.Points ℝ ≃ₜ* HarrisRealGroup n (E →+* ℝ) C.distinguished := by
  letI : Module.Finite ℚ A := D.finite_rat
  letI : Module.Finite E A := Module.Finite.of_restrictScalars_finite ℚ E A
  letI : Fintype (E →+* ℝ) := Fintype.ofFinite _
  letI : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ (ℝ ⊗[ℚ] A)
  letI : ContinuousAdd (ℝ ⊗[ℚ] A) := IsModuleTopology.toContinuousAdd ℝ _
  letI : IsModuleTopology ℝ ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) :=
    isModuleTopologyOfFiniteDimensional
  let e := D.realMatrixEquiv C
  have hf : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hb : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  exact
    { toMulEquiv := C.realSimilitudesEquiv D.totallyRealBasis
      continuous_toFun := Continuous.subtype_mk
        (((hf.units_map e.toMonoidHom).comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk
        (((hb.units_map e.symm.toMonoidHom).comp
          (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) _ }

omit [IsScalarTower ℚ K A] in
theorem realChartHomeomorph_apply (g : D.rationalInvolution.Points ℝ) :
    D.realChartHomeomorph C g = C.realSimilitudesEquiv D.totallyRealBasis g :=
  rfl

/-- **The compact part of `K_∞`**: the elements of Kottwitz's `K_∞` with multiplier one. -/
def archimedeanCompact : Subgroup (D.rationalInvolution.Points ℝ) :=
  D.archimedeanCentralizer C ⊓ (Points.multiplier D.rationalInvolution ℝ).ker

omit [IsScalarTower ℚ K A] in
theorem mem_archimedeanCompact_iff (g : D.rationalInvolution.Points ℝ) :
    g ∈ D.archimedeanCompact C ↔
      g ∈ D.archimedeanCentralizer C ∧ Points.multiplier D.rationalInvolution ℝ g = 1 :=
  Iff.rfl

omit [IsScalarTower ℚ K A] in
/-- The real matrix chart carries the compact part of `K_∞` onto `harrisCompactPart`. -/
theorem archimedeanCompact_eq_comap :
    D.archimedeanCompact C =
      (harrisCompactPart (n := n) (I := E →+* ℝ) (d := C.distinguished)).comap
        (D.realChartHomeomorph C).toMonoidHom := by
  ext g
  rw [mem_archimedeanCompact_iff, Subgroup.mem_comap, mem_harrisCompactPart_iff]
  change _ ↔ C.realSimilitudesEquiv D.totallyRealBasis g ∈ harrisKInfinity n _ _ ∧
    (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).multiplier
      (C.realSimilitudesEquiv D.totallyRealBasis g) = 1
  rw [D.realSimilitudesEquiv_mem_harrisKInfinity C]
  exact and_congr Iff.rfl
    (Eq.congr_left (C.realSimilitudesEquiv_multiplier D.totallyRealBasis g)).symm

omit [IsScalarTower ℚ K A] in
/-- **Maximal compactness.** Under Harris's rank alternative, the compact part of `K_∞` is a
maximal compact subgroup of `GG(ℝ)`. -/
theorem archimedeanCompact_isMaximalCompact (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished) :
    Langlands.CompactIwasawa.IsMaximalCompact (D.archimedeanCompact C) := by
  rw [D.archimedeanCompact_eq_comap C]
  refine (Langlands.CompactIwasawa.isMaximalCompact_comap_equiv (D.realChartHomeomorph C)).mpr ?_
  exact harrisCompactPart_isMaximalCompact fun g =>
    harrisRealGroup_multiplier_positive (Nat.zero_lt_of_lt C.rank_gt_one) hr g

/-- The compact part of `K_∞` on the infinite adelic points `GG(𝔸_{ℚ,∞}) ≅ GG(ℝ)`. -/
def infiniteArchimedeanCompact :
    Subgroup (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :=
  (D.archimedeanCompact C).comap D.infiniteAdelicPointsContinuousEquiv.toMonoidHom

theorem infiniteArchimedeanCompact_isMaximalCompact (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished) :
    Langlands.CompactIwasawa.IsMaximalCompact (D.infiniteArchimedeanCompact C) :=
  (Langlands.CompactIwasawa.isMaximalCompact_comap_equiv
    D.infiniteAdelicPointsContinuousEquiv).mpr (D.archimedeanCompact_isMaximalCompact C hr)

/-- **A maximal compact subgroup of `GG(𝔸)` adapted to `K_∞`.** Under Harris's rank alternative
there is a maximal compact subgroup of the adelic points of the similitude group scheme whose
archimedean factor is the compact part of Kottwitz's `K_∞`. -/
theorem exists_maximalCompact_archimedeanCompact (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished) :
    ∃ Kmax : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme),
      AdelicGroupPoints.IsMaximalCompactSubgroup ℚ D.rationalGroupScheme Kmax ∧
        Kmax.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom =
          D.infiniteArchimedeanCompact C := by
  have hG := D.rationalGroupScheme_isConnectedReductive C
  obtain ⟨K₀, hK₀⟩ := AdelicGroupPoints.parabolicIwasawaStatement ℚ D.rationalGroupScheme hG
    D.rationalGroupScheme (𝟙 _) hG.isParabolicSubgroup_id
  refine ⟨AdelicGroupPoints.factorSubgroup ℚ D.rationalGroupScheme
    (D.infiniteArchimedeanCompact C)
    (K₀.comap (AdelicGroupPoints.ofFinite ℚ D.rationalGroupScheme).toMonoidHom), ?_, ?_⟩
  · exact AdelicGroupPoints.isMaximalCompactSubgroup_factorSubgroup_iff.mpr
      ⟨D.infiniteArchimedeanCompact_isMaximalCompact C hr, hK₀.isMaximalCompact_comap_ofFinite⟩
  · exact AdelicGroupPoints.comap_ofInfinite_factorSubgroup _ _

end Langlands.Shimura.CentralSimpleUnitaryData
