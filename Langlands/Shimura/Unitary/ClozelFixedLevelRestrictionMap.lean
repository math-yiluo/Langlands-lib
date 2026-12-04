import Langlands.Shimura.Unitary.ClozelFixedLevelRestriction
import Langlands.Global.AdelicCanonicalLevelAverage
import Langlands.Representation.Exponents.SplitComponentWeights
import Mathlib.Analysis.Normed.Operator.Extend

/-! # The bounded restriction map at fixed level for Clozel's similitudes -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.LeftCosetSpace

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
local notation "μ" => canonicalMeasure ℚ U
local notation "ν" => canonicalMeasure ℚ G
local notation "H" => Lp ℂ 2 ν

variable (hG : IsConnectedReductive D.rationalGroupScheme)
  (ψ : AdelicGroupPoints ℚ (Gm (Spec (CommRingCat.of ℚ))).toGrp →ₜ* ℂˣ)

local notation "π" => canonicalL2RightAction ℚ G centralSplitTorusCharacter.{0} hG

/-- The scalar-character component of the canonical similitude \(L^2\). -/
abbrev ClozelScalarL2 :=
  characterSpace ((π).comp (scalar).toMonoidHom) ψ.toMonoidHom 1

theorem mem_clozelScalarL2 (v : H) :
    v ∈ D.ClozelScalarL2 hG ψ ↔ ∀ s : Sₐ, π (scalar s) v = (ψ s : ℂ) • v := by
  simp only [ClozelScalarL2, mem_characterSpace, MonoidHom.comp_apply,
    pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
  rfl

theorem isClosed_clozelScalarL2 : IsClosed (D.ClozelScalarL2 hG ψ : Set H) := by
  have hg (s : Sₐ) : IsClosed {v : H | π (scalar s) v = (ψ s : ℂ) • v} :=
    isClosed_eq (canonicalL2BoundedRightAction hG (scalar s)).continuous
      (continuous_const_smul _)
  convert isClosed_iInter hg using 1
  ext v
  simp only [SetLike.mem_coe, D.mem_clozelScalarL2, mem_iInter, mem_setOf_eq]

theorem clozelScalarL2_invariant (g : Gₐ) {v : H} (hv : v ∈ D.ClozelScalarL2 hG ψ) :
    π g v ∈ D.ClozelScalarL2 hG ψ := by
  rw [D.mem_clozelScalarL2] at hv ⊢
  intro s
  have hc : Commute (scalar s) g :=
    commute_of_mem_center (AlgebraInvolution.SchemeModel.scalarTorus_isCentral D.rationalBasis
      D.rationalInvolution ((algSpec R).obj (op (CommAlgCat.of ℚ (Adeles ℚ)))) s) g
  calc
    π (scalar s) (π g v) = π g (π (scalar s) v) :=
      congrArg (fun f : Module.End ℂ H => f v) ((hc.map π).eq)
    _ = (ψ s : ℂ) • π g v := by rw [hv, map_smul]

variable (L : Subgroup (FiniteAdelicGroupPoints ℚ D.rationalGroupScheme))

local notation "K" => L.map (ofFinite ℚ G).toMonoidHom

/-- Similitude \(L^2\) classes of scalar character `ψ` and finite level `L`. -/
abbrev ClozelFixedScalarL2 := fixedCharacterSpace π (scalar).toMonoidHom ψ.toMonoidHom K 1

theorem mem_clozelFixedScalarL2 (v : H) :
    v ∈ D.ClozelFixedScalarL2 hG ψ L ↔
      (∀ k : K, π k v = v) ∧ v ∈ D.ClozelScalarL2 hG ψ :=
  Submodule.mem_inf

variable [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)]

local notation "R₀" => canonicalContinuousRightAction («G» := G)
local notation "π₀" =>
  (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp R₀ : Representation ℂ Gₐ C(X, ℂ))
local notation "B" => canonicalContinuousToL2 hG

/-- Continuous functions of scalar character `ψ` and finite level `L`. -/
abbrev ClozelFixedScalarContinuous :=
  fixedCharacterSpace π₀ (scalar).toMonoidHom ψ.toMonoidHom K 1

theorem mem_clozelFixedScalarContinuous (f : C(X, ℂ)) :
    f ∈ D.ClozelFixedScalarContinuous ψ L ↔
      (∀ k : K, R₀ k f = f) ∧ (∀ s : Sₐ, R₀ (scalar s) f = (ψ s : ℂ) • f) := by
  simp only [ClozelFixedScalarContinuous, fixedCharacterSpace, Submodule.mem_inf,
    mem_characterSpace, pow_one, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, sub_eq_zero]
  rfl

theorem canonicalContinuousToL2_mem_clozelFixedScalarL2_iff (f : C(X, ℂ)) :
    B f ∈ D.ClozelFixedScalarL2 hG ψ L ↔ f ∈ D.ClozelFixedScalarContinuous ψ L := by
  rw [D.mem_clozelFixedScalarL2, D.mem_clozelScalarL2, D.mem_clozelFixedScalarContinuous]
  have hB (g : Gₐ) : B (R₀ g f) = π g (B f) := canonicalContinuousToL2_intertwines hG g f
  simp_rw [← hB, ← map_smul, (canonicalContinuousToL2_injective hG).eq_iff]

/-- The continuous members of the fixed-level scalar-character space embed in \(L^2\). -/
def clozelFixedScalarToL2 :
    D.ClozelFixedScalarContinuous ψ L →ₗ[ℂ] D.ClozelFixedScalarL2 hG ψ L :=
  ((B).toLinearMap.comp (D.ClozelFixedScalarContinuous ψ L).subtype).codRestrict _
    (fun f => (D.canonicalContinuousToL2_mem_clozelFixedScalarL2_iff hG ψ L f).mpr f.property)

theorem denseRange_clozelFixedScalarToL2 (hLc : IsCompact (L : Set Gf)) :
    DenseRange (D.clozelFixedScalarToL2 hG ψ L) := by
  rw [Metric.denseRange_iff]
  intro w ε hε
  have hK : IsCompact (K : Set Gₐ) := hLc.image (ofFinite ℚ G).continuous
  obtain ⟨hwfix, hwχ⟩ := (D.mem_clozelFixedScalarL2 hG ψ L w).mp w.property
  obtain ⟨f, hfχ, hffix, hfclose⟩ := exists_canonicalL2ContinuousRepresentative_close_at_level
    hG K hK (D.ClozelScalarL2 hG ψ) (D.isClosed_clozelScalarL2 hG ψ)
    (fun g v hv => D.clozelScalarL2_invariant hG ψ g hv) w hwχ hwfix (ε / 2) (half_pos hε)
  have hmem : f ∈ D.ClozelFixedScalarContinuous ψ L :=
    (D.canonicalContinuousToL2_mem_clozelFixedScalarL2_iff hG ψ L f).mp
      ((D.mem_clozelFixedScalarL2 hG ψ L _).mpr
        ⟨fun k => (canonicalContinuousToL2_intertwines hG k f).symm.trans
          (congrArg B (hffix k)), hfχ⟩)
  refine ⟨⟨f, hmem⟩, ?_⟩
  change dist w.val (B f) < ε
  rw [dist_comm, dist_eq_norm]
  exact hfclose.trans_lt (half_lt_self hε)

variable (hU : IsConnectedReductive D.rationalUnitaryGroupScheme) [CompactSpace (CanonicalQuotient ℚ D.rationalUnitaryGroupScheme)] (hD : D.IsDivision)

/-- Restriction of a continuous vector to the canonical unitary quotient, as an \(L^2\) class. -/
def clozelFixedScalarContinuousRestriction :
    D.ClozelFixedScalarContinuous ψ L →ₗ[ℂ] Lp ℂ 2 μ :=
  (canonicalContinuousToL2 hU).toLinearMap.comp
    ((ContinuousMap.compCLM ℂ ℂ
        (⟨D.clozelUnitaryQuotientMap hD, D.continuous_clozelUnitaryQuotientMap hD⟩ : C(Y, X))).toLinearMap.comp
      (D.ClozelFixedScalarContinuous ψ L).subtype)

variable {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ) [Module.Finite ℚ A]
  (hpos : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished) (hL : IsOpen (L : Set (FiniteAdelicGroupPoints ℚ D.rationalGroupScheme)))

include hpos hL in
theorem exists_bound_clozelFixedScalarContinuousRestriction (hψ : ∀ s : Sₐ, ‖(ψ s : ℂ)‖ = 1) :
    ∃ c : ℝ, ∀ f : D.ClozelFixedScalarContinuous ψ L,
      ‖D.clozelFixedScalarContinuousRestriction ψ L hU hD f‖ ≤
        c * ‖D.clozelFixedScalarToL2 hG ψ L f‖ := by
  obtain ⟨hm, hb⟩ := D.clozelFixedLevelRestriction_sqNorm_bound C hD hpos L hL
  let m := D.clozelFixedLevelRestrictionMass C hpos L hL
  let b := (μ univ).toReal
  letI : IsFiniteMeasure μ := canonicalMeasure_isFiniteMeasure hU
  letI : IsFiniteMeasure ν := canonicalMeasure_isFiniteMeasure hG
  have ha : 0 < m * (ν univ).toReal :=
    mul_pos hm (ENNReal.toReal_pos (canonicalMeasure_univ_pos hG).ne' (measure_ne_top ν _))
  have hb₀ : 0 ≤ b := ENNReal.toReal_nonneg
  let c := Real.sqrt (b / (m * (ν univ).toReal))
  have hc : c ^ 2 = b / (m * (ν univ).toReal) := Real.sq_sqrt (div_nonneg hb₀ ha.le)
  refine ⟨c, fun f => ?_⟩
  obtain ⟨hfix, hcov⟩ := (D.mem_clozelFixedScalarContinuous ψ L f).mp f.property
  have hs (s : Sₐ) (q : X) : ‖f.val (rightTranslate Γ (scalar s) q)‖ = ‖f.val q‖ := by
    have h := DFunLike.congr_fun (hcov s) q
    change f.val (rightTranslate Γ (scalar s) q) = (ψ s : ℂ) * f.val q at h
    rw [h, norm_mul, hψ, one_mul]
  have hk (k : L) (q : X) : f.val (rightTranslate Γ (ofFinite ℚ G k) q) = f.val q :=
    DFunLike.congr_fun (hfix ⟨_, k.val, k.property, rfl⟩) q
  have h := hb f.val hs hk
  let u := D.clozelFixedScalarContinuousRestriction ψ L hU hD f
  let v := B f.val
  have hu : ‖u‖ ^ 2 = ∫ y, ‖f.val (D.clozelUnitaryQuotientMap hD y)‖ ^ 2 ∂μ :=
    canonicalContinuousToL2_norm_sq hU _
  rw [← hu, ← canonicalContinuousToL2_norm_sq hG f.val] at h
  change (m * (ν univ).toReal) * ‖u‖ ^ 2 ≤ b * ‖v‖ ^ 2 at h
  change ‖u‖ ≤ c * ‖v‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, hc, div_mul_eq_mul_div]
  exact (le_div_iff₀ ha).mpr (by rwa [mul_comm])

include hpos hL in
/-- The pointwise restriction of continuous functions extends boundedly to the
finite-level scalar-character subspace of the canonical \(L^2\). -/
theorem exists_clozelFixedScalarRestriction (hLc : IsCompact (L : Set Gf))
    (hψ : ∀ s : Sₐ, ‖(ψ s : ℂ)‖ = 1) :
    ∃ Tr : D.ClozelFixedScalarL2 hG ψ L →L[ℂ] Lp ℂ 2 μ,
      ∀ f, Tr (D.clozelFixedScalarToL2 hG ψ L f) =
        D.clozelFixedScalarContinuousRestriction ψ L hU hD f := by
  let j := D.clozelFixedScalarToL2 hG ψ L
  let res := D.clozelFixedScalarContinuousRestriction ψ L hU hD
  have hden := D.denseRange_clozelFixedScalarToL2 hG ψ L hLc
  have hb := D.exists_bound_clozelFixedScalarContinuousRestriction hG ψ L hU hD C hpos hL hψ
  exact ⟨res.extendOfNorm j, LinearMap.extendOfNorm_eq hden hb⟩

end Langlands.Shimura.CentralSimpleUnitaryData
