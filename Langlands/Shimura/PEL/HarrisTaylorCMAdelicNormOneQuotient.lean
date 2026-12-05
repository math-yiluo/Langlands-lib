import Langlands.Shimura.PEL.HarrisTaylorCMCompactComponentsProof
import Langlands.Shimura.PEL.HarrisTaylorCMComponentTransport
import Langlands.Global.LeftCosetHaarMeasure
import Langlands.Shimura.Unitary.HarrisPositiveSimilitudes
import Langlands.Shimura.Unitary.HarrisUnitaryMaximalCompact

/-!
# The norm-one adelic quotient of the Harris similitude group

On `G(ℝ) × G(𝔸_f)` (with `G(ℝ)` in Harris's matrix chart) the adelic absolute value of the
multiplier `N(t, g) = |ν(t)| · ‖ν(g)‖_f` is a continuous character, trivial on the rational
points by the product formula. Its kernel `G(𝔸)¹` contains the rational points as a discrete
subgroup, and for a division algebra the quotient `G(ℚ) \ G(𝔸)¹` is compact
(`compactSpace_cmHarrisAdelicNormOneQuotient`).

See `HarrisTaylorCMAdelicNormOneQuotient.md`.
-/

noncomputable section

open NumberField _root_.Algebra Topology CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.QuotientIntegration
open scoped Classical NNReal CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup n I d
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "j" => (harrisArchimedeanInvolution n I d).unitaryInclusion
local notation "νℝ" => AlgebraInvolution.multiplier (harrisArchimedeanInvolution n I d)
local notation "νf" => AlgebraInvolution.Points.multiplier D.rationalInvolution (FiniteAdeles ℚ)
local notation "K∞" => harrisKInfinity n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "z" => harrisSplitCentralScalar n I d

/-- The adelic absolute value `N(t, g) = |ν(t)| · ‖ν(g)‖_f` of the multiplier on
`G(ℝ) × G(𝔸_f)`. -/
def cmHarrisAdelicMultiplierNorm :
    HarrisRealGroup n (E →+* ℝ) C.distinguished × D.rationalInvolution.FiniteAdelicPoints →* ℝ where
  toFun p := |((νℝ p.1 : ℝˣ) : ℝ)| *
    ((IdeleAbsoluteValue.finiteValue ℚ (νf p.2) : ℝ≥0) : ℝ)
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, _root_.map_mul, Units.val_mul, abs_mul, NNReal.coe_mul]
    ring

theorem cmHarrisAdelicMultiplierNorm_apply (p : Gℝ × Gf) :
    cmHarrisAdelicMultiplierNorm D C p = |((νℝ p.1 : ℝˣ) : ℝ)| *
      ((IdeleAbsoluteValue.finiteValue ℚ (νf p.2) : ℝ≥0) : ℝ) := rfl

theorem continuous_cmHarrisAdelicMultiplierNorm :
    Continuous (cmHarrisAdelicMultiplierNorm D C) := by
  have h1 : Continuous fun p : Gℝ × Gf => ((νℝ p.1 : ℝˣ) : ℝ) :=
    Units.continuous_val.comp ((continuous_snd.comp continuous_subtype_val).comp continuous_fst)
  have h2 : Continuous fun p : Gℝ × Gf =>
      ((IdeleAbsoluteValue.finiteValue ℚ (νf p.2) : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp
      ((IdeleAbsoluteValue.finite ℚ).continuous.comp
        ((Points.continuous_multiplier D.rationalInvolution (FiniteAdeles ℚ)).comp continuous_snd)))
  exact h1.abs.mul h2

/-- The norm-one adelic group `G(𝔸)¹ = {(t, g) : |ν(t)| · ‖ν(g)‖_f = 1}`. -/
def cmHarrisAdelicNormOne :
    Subgroup (HarrisRealGroup n (E →+* ℝ) C.distinguished ×
      D.rationalInvolution.FiniteAdelicPoints) :=
  (cmHarrisAdelicMultiplierNorm D C).toHomUnits.ker

theorem mem_cmHarrisAdelicNormOne (p : Gℝ × Gf) :
    p ∈ cmHarrisAdelicNormOne D C ↔ cmHarrisAdelicMultiplierNorm D C p = 1 := by
  change (cmHarrisAdelicMultiplierNorm D C).toHomUnits p = 1 ↔ _
  rw [Units.ext_iff]
  rfl

theorem isClosed_cmHarrisAdelicNormOne :
    IsClosed (cmHarrisAdelicNormOne D C : Set (Gℝ × Gf)) := by
  have h : (cmHarrisAdelicNormOne D C : Set (Gℝ × Gf)) =
      cmHarrisAdelicMultiplierNorm D C ⁻¹' {1} := by
    ext p
    exact mem_cmHarrisAdelicNormOne D C p
  rw [h]
  exact isClosed_singleton.preimage (continuous_cmHarrisAdelicMultiplierNorm D C)

/-- The diagonal embedding of the rational similitudes in `G(ℝ) × G(𝔸_f)`. -/
def cmHarrisAdelicDiagonal :
    D.rationalInvolution.similitudes →*
      HarrisRealGroup n (E →+* ℝ) C.distinguished × D.rationalInvolution.FiniteAdelicPoints :=
  C.rationalMap.prod D.rationalInvolution.finiteAdelicDiagonal

/-- **Product formula**: the multiplier norm is trivial on rational points. -/
theorem cmHarrisAdelicMultiplierNorm_diagonal (c : D.rationalInvolution.similitudes) :
    cmHarrisAdelicMultiplierNorm D C (cmHarrisAdelicDiagonal D C c) = 1 := by
  set q : ℚˣ := D.rationalInvolution.multiplier c
  have hR : ((νℝ (C.rationalMap c) : ℝˣ) : ℝ) = ((q : ℚ) : ℝ) := rfl
  have hF : ((IdeleAbsoluteValue.finiteValue ℚ
      (νf (D.rationalInvolution.finiteAdelicDiagonal c)) : ℝ≥0) : ℝ) = |((q : ℚ) : ℝ)|⁻¹ := by
    rw [IdeleAbsoluteValue.finiteValue_eq_norm]
    change ‖algebraMap ℚ (FiniteAdeles ℚ) (q : ℚ)‖ = _
    rw [NumberField.FiniteAdeleRing.coe_norm_eq_inv_abs_norm q.ne_zero, Algebra.norm_self]
    push_cast
    rfl
  rw [cmHarrisAdelicMultiplierNorm_apply]
  change |((νℝ (C.rationalMap c) : ℝˣ) : ℝ)| *
    ((IdeleAbsoluteValue.finiteValue ℚ (νf (D.rationalInvolution.finiteAdelicDiagonal c)) :
      ℝ≥0) : ℝ) = 1
  rw [hR, hF]
  have hq : ((q : ℚ) : ℝ) ≠ 0 := by exact_mod_cast q.ne_zero
  exact mul_inv_cancel₀ (abs_ne_zero.mpr hq)

theorem cmHarrisAdelicDiagonal_mem (c : D.rationalInvolution.similitudes) :
    cmHarrisAdelicDiagonal D C c ∈ cmHarrisAdelicNormOne D C :=
  (mem_cmHarrisAdelicNormOne D C _).mpr (cmHarrisAdelicMultiplierNorm_diagonal D C c)

/-- The rational points as a subgroup of the norm-one adelic group. -/
def cmHarrisAdelicRationalLattice : Subgroup (cmHarrisAdelicNormOne D C) :=
  (cmHarrisAdelicDiagonal D C).range.comap (cmHarrisAdelicNormOne D C).subtype

theorem mem_cmHarrisAdelicRationalLattice (x : cmHarrisAdelicNormOne D C) :
    x ∈ cmHarrisAdelicRationalLattice D C ↔ ∃ c, cmHarrisAdelicDiagonal D C c = x.1 :=
  Iff.rfl


theorem cmHarrisAdelicMultiplierNorm_pos (p : Gℝ × Gf) : 0 < cmHarrisAdelicMultiplierNorm D C p := by
  rw [cmHarrisAdelicMultiplierNorm_apply]
  refine mul_pos (abs_pos.mpr (Units.ne_zero _)) ?_
  change (0 : ℝ) < ((IdeleAbsoluteValue.finite ℚ (νf p.2) : ℝ≥0ˣ) : ℝ≥0)
  exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))

/-! ### Topology -/

/-- `G(ℝ) × G(𝔸_f)` is locally compact, second countable and Hausdorff, as the adelic points of
the rational group scheme. -/
theorem cmHarrisAdelic_topology :
    LocallyCompactSpace (Gℝ × Gf) ∧ SecondCountableTopology (Gℝ × Gf) ∧ T2Space (Gℝ × Gf) := by
  let : IsScalarTower ℚ F A := isScalarTower_rat F A
  let G := D.rationalGroupScheme
  have hG := D.rationalSimilitudes_connectedReductive C
  let : Smooth G.X.hom := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let h := (D.harrisAdelicHomeomorph C).toHomeomorph
  exact ⟨h.locallyCompactSpace_iff.mp inferInstance, h.symm.secondCountableTopology,
    h.symm.isEmbedding.t2Space⟩

instance cmHarrisAdelicNormOne_locallyCompactSpace :
    LocallyCompactSpace (cmHarrisAdelicNormOne D C) :=
  haveI := (cmHarrisAdelic_topology D C).1
  (isClosed_cmHarrisAdelicNormOne D C).locallyCompactSpace

instance cmHarrisAdelicNormOne_secondCountableTopology :
    SecondCountableTopology (cmHarrisAdelicNormOne D C) :=
  haveI := (cmHarrisAdelic_topology D C).2.1
  TopologicalSpace.Subtype.secondCountableTopology (cmHarrisAdelicNormOne D C : Set (Gℝ × Gf))

instance cmHarrisAdelicNormOne_t2Space : T2Space (cmHarrisAdelicNormOne D C) :=
  haveI := (cmHarrisAdelic_topology D C).2.2
  inferInstance

instance cmHarrisAdelicNormOne_polishSpace : PolishSpace (cmHarrisAdelicNormOne D C) :=
  locallyCompactGroup_polishSpace _

instance cmHarrisAdelicNormOne_measurableSpace : MeasurableSpace (cmHarrisAdelicNormOne D C) :=
  borel _

instance cmHarrisAdelicNormOne_borelSpace : BorelSpace (cmHarrisAdelicNormOne D C) := ⟨rfl⟩

/-! ### Discreteness of the rational points -/

/-- The rational points form a discrete subset of `G(ℝ) × G(𝔸_f)`. -/
theorem isDiscrete_cmHarrisAdelicDiagonal_range :
    IsDiscrete ((cmHarrisAdelicDiagonal D C).range : Set (Gℝ × Gf)) := by
  let : IsScalarTower ℚ F A := isScalarTower_rat F A
  let G := D.rationalGroupScheme
  let e := D.harrisAdelicHomeomorph C
  have hReq : e '' (rationalSubgroup ℚ G : Set (AdelicGroupPoints ℚ G)) =
      ((cmHarrisAdelicDiagonal D C).range : Set (Gℝ × Gf)) := by
    ext x
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      obtain ⟨c, rfl⟩ := D.harrisRationalPointEquiv.surjective q
      exact ⟨c, (D.harrisAdelicHomeomorph_rational C c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, ⟨D.harrisRationalPointEquiv c, rfl⟩, D.harrisAdelicHomeomorph_rational C c⟩
  have hG := D.rationalSimilitudes_connectedReductive C
  let : Smooth G.X.hom := hG.smooth
  exact hReq ▸ (isDiscrete_rationalSubgroup ℚ G).image e.toHomeomorph.isEmbedding.isInducing

/-- The rational points form a discrete subgroup of the norm-one group. -/
theorem isDiscrete_cmHarrisAdelicRationalLattice :
    IsDiscrete (cmHarrisAdelicRationalLattice D C : Set (cmHarrisAdelicNormOne D C)) :=
  (isDiscrete_cmHarrisAdelicDiagonal_range D C).preimage continuous_subtype_val.continuousOn
    Subtype.val_injective

/-! ### Compactness of the quotient -/

/-- The positive square root of the inverse multiplier norm, as a unit. -/
def cmHarrisAdelicNormRoot (p : Gℝ × Gf) : ℝˣ :=
  Units.mk0 (Real.sqrt (cmHarrisAdelicMultiplierNorm D C p)⁻¹)
    (Real.sqrt_ne_zero'.mpr (inv_pos.mpr (cmHarrisAdelicMultiplierNorm_pos D C p)))

theorem continuous_cmHarrisAdelicNormRoot : Continuous (cmHarrisAdelicNormRoot D C) := by
  have hN := continuous_cmHarrisAdelicMultiplierNorm D C
  have hpos := cmHarrisAdelicMultiplierNorm_pos D C
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact (hN.inv₀ fun p => (hpos p).ne').sqrt
  · change Continuous fun p => (Real.sqrt (cmHarrisAdelicMultiplierNorm D C p)⁻¹)⁻¹
    exact ((hN.inv₀ fun p => (hpos p).ne').sqrt).inv₀ fun p =>
      Real.sqrt_ne_zero'.mpr (inv_pos.mpr (hpos p))

/-- **Compactness of `G(ℚ) \ G(𝔸)¹`** for a division algebra. -/
theorem compactSpace_cmHarrisAdelicNormOneQuotient (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) :
    CompactSpace (LeftCosetSpace (cmHarrisAdelicRationalLattice D C)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  let : IsScalarTower ℚ F A := isScalarTower_rat F A
  let G := D.rationalGroupScheme
  have hG := D.rationalSimilitudes_connectedReductive C
  let : Smooth G.X.hom := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : CompactSpace Kc := compactSpace_harrisUnitaryCompact n I d
  let e := D.harrisAdelicHomeomorph C
  let T := RestrictionSplitCentre.canonicalTorus ℚ G
  let i := RestrictionSplitCentre.canonicalComponent ℚ G
  have hi := RestrictionSplitCentre.isSplitComponent_canonicalComponent ℚ G
  let Z := PositiveRealTorus.positivePointMap ℚ G T i
  have hc (a : PositiveRealTorus.intrinsicSubgroup ℚ T) (y : AdelicGroupPoints ℚ G) :
      Commute (Z a) y :=
    PositiveRealTorus.positivePointMap_commute ℚ G T i hi.1.2 a y
  have hk (a : PositiveRealTorus.intrinsicSubgroup ℚ T) : (e (Z a)).1 ∈ K∞ := by
    rw [harrisKInfinity, ConjugationHom.stabilizer_eq_centralizer, Subgroup.mem_centralizer_iff]
    intro k _
    have h := congrArg (fun y : AdelicGroupPoints ℚ G => (e y).1) (hc a (e.symm (k, 1))).eq
    simpa only [_root_.map_mul, Prod.fst_mul, ContinuousMulEquiv.apply_symm_apply] using h.symm
  have hf (a : PositiveRealTorus.intrinsicSubgroup ℚ T) : (e (Z a)).2 = 1 := by
    change (D.harrisAdelicHomeomorph C (Z a)).2 = 1
    rw [D.harrisAdelicHomeomorph_snd]
    rw [RepresentationGrowth.finite_positivePointMap ℚ T i hi.1.1.1 a, _root_.map_one]
  obtain ⟨Ω, hΩ, hcover⟩ := D.hasCompactNormOneRationalCover hG hdiv
  -- the compact set of representatives
  let ψ : normOneSubgroup ℚ G × Kc → Gℝ × Gf := fun x =>
    (z (cmHarrisAdelicNormRoot D C (e x.1.val)) * j x.2.val, 1) * e x.1.val
  have hψ : Continuous ψ := by
    have h1 : Continuous fun x : normOneSubgroup ℚ G × Kc => e x.1.val :=
      e.continuous.comp (continuous_subtype_val.comp continuous_fst)
    refine Continuous.mul ?_ h1
    refine Continuous.prodMk ?_ continuous_const
    exact ((Langlands.Shimura.continuous_harrisSplitCentralScalar n I d).comp
      ((continuous_cmHarrisAdelicNormRoot D C).comp h1)).mul
        (Langlands.Shimura.continuous_unitaryInclusion.comp
          (continuous_subtype_val.comp continuous_snd))
  let Kψ : Set (Gℝ × Gf) := ψ '' (Ω ×ˢ Set.univ)
  have hKψ : IsCompact Kψ := (hΩ.prod isCompact_univ).image hψ
  have := (cmHarrisAdelic_topology D C).2.2
  let K₁ : Set (cmHarrisAdelicNormOne D C) := Subtype.val ⁻¹' Kψ
  have hK₁ : IsCompact K₁ :=
    (isClosed_cmHarrisAdelicNormOne D C).isClosedEmbedding_subtypeVal.isCompact_preimage hKψ
  have hsurj : LeftCosetSpace.mk (cmHarrisAdelicRationalLattice D C) '' K₁ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective _ q
    let x := e.symm y.val
    obtain ⟨⟨a, w⟩, hw⟩ :=
      (RestrictionSplitCentre.intrinsicNormOneDecomposition ℚ G hG).surjective x
    change Z a * w.val = x at hw
    obtain ⟨q', hq'⟩ := hcover w
    obtain ⟨c, rfl⟩ := D.harrisRationalPointEquiv.surjective q'
    let om : normOneSubgroup ℚ G := rationalNormOne ℚ G (D.harrisRationalPointEquiv c) * w
    have hom : om.val = rational ℚ G (D.harrisRationalPointEquiv c) * w.val := rfl
    have hdc : e (rational ℚ G (D.harrisRationalPointEquiv c)) = cmHarrisAdelicDiagonal D C c :=
      D.harrisAdelicHomeomorph_rational C c
    -- `d(c) y = e(Z a) e(om)`
    have hy : cmHarrisAdelicDiagonal D C c * y.val = e (Z a) * e om.val := by
      have hx : y.val = e x := (e.apply_symm_apply y.val).symm
      rw [← hdc, hom, ← _root_.map_mul, hx, ← _root_.map_mul, ← hw]
      congr 1
      rw [← mul_assoc, ← mul_assoc, (hc a (rational ℚ G (D.harrisRationalPointEquiv c))).eq]
    let k : K∞ := ⟨(e (Z a)).1, hk a⟩
    let kc := harrisKInfinityUnitaryProjection n I d hn k
    have hkc : j kc.val = (z (harrisAbsMultiplierRoot n I d k.val))⁻¹ * k.val :=
      harrisKInfinityUnitaryProjection_inclusion n I d hn k
    -- the multiplier norm of `e(Z a)` is inverse to that of `e(om)`
    have hN : |((νℝ k.val : ℝˣ) : ℝ)| * cmHarrisAdelicMultiplierNorm D C (e om.val) = 1 := by
      have h1 := (mem_cmHarrisAdelicNormOne D C _).mp y.2
      have h2 := congrArg (cmHarrisAdelicMultiplierNorm D C) hy
      rw [_root_.map_mul, _root_.map_mul, cmHarrisAdelicMultiplierNorm_diagonal, h1, one_mul] at h2
      have hZ : e (Z a) = (k.val, 1) := Prod.ext rfl (hf a)
      have hk1 : cmHarrisAdelicMultiplierNorm D C (k.val, 1) = |((νℝ k.val : ℝˣ) : ℝ)| := by
        rw [cmHarrisAdelicMultiplierNorm_apply]
        simp only [_root_.map_one, NNReal.coe_one, mul_one]
      rw [hZ, hk1] at h2
      exact h2.symm
    have hroot : harrisAbsMultiplierRoot n I d k.val = cmHarrisAdelicNormRoot D C (e om.val) := by
      apply Units.ext
      change Real.sqrt |((νℝ k.val : ℝˣ) : ℝ)| =
        Real.sqrt (cmHarrisAdelicMultiplierNorm D C (e om.val))⁻¹
      rw [eq_inv_of_mul_eq_one_left hN]
    have hψom : ψ (om, kc) = cmHarrisAdelicDiagonal D C c * y.val := by
      rw [hy]
      change (z (cmHarrisAdelicNormRoot D C (e om.val)) * j kc.val, (1 : Gf)) * e om.val = _
      rw [hkc, ← hroot, mul_inv_cancel_left]
      congr 1
      exact Prod.ext rfl (hf a).symm
    let g0 : cmHarrisAdelicNormOne D C := ⟨cmHarrisAdelicDiagonal D C c⁻¹, cmHarrisAdelicDiagonal_mem D C _⟩
    have hg0 : g0 ∈ cmHarrisAdelicRationalLattice D C := ⟨c⁻¹, rfl⟩
    refine ⟨g0⁻¹ * y, ?_, ?_⟩
    · refine ⟨(om, kc), ⟨hq', Set.mem_univ _⟩, ?_⟩
      rw [hψom]
      change _ = (cmHarrisAdelicDiagonal D C c⁻¹)⁻¹ * y.val
      rw [_root_.map_inv, inv_inv]
    · exact LeftCosetSpace.mk_subgroup_mul _ ⟨g0⁻¹, (cmHarrisAdelicRationalLattice D C).inv_mem hg0⟩ y
  exact ⟨hsurj ▸ hK₁.image (LeftCosetSpace.continuous_mk _)⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
