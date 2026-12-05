import Langlands.Sheaf.Equivariant.SmoothFormCutoffs
import Langlands.Shimura.PEL.HarrisTaylorCMComponentCovering
import Langlands.Shimura.PEL.HarrisTaylorCMPositiveDomain
import Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMBettiComponentPatches
import Langlands.Shimura.Unitary.HarrisUnitaryDomainOpen
import Langlands.Shimura.Unitary.HarrisUnitaryBallFrame
import Langlands.Shimura.Unitary.HarrisRealMultiplierPositive
import Langlands.Shimura.PEL.HarrisTaylorCMCompactComponentsProof
import Langlands.Cohomology.CompactSpaceAcyclicity
import Langlands.Cohomology.ExactBaseChange.ResolutionMap

/-! # The ball cover of the Harris CM double quotient and its de Rham complex

When every real multiplier of the real Harris group is positive, dividing an element by the
real scalar `√ν(a)` gives a homomorphism `harrisNormOne` to the norm-one group. Then the ball
`harrisNegativeBallSet r` is homeomorphic to the similitude domain `X`
(`harrisBallDomainHomeomorph`), equivariantly for this normalization. The single adelic double
quotient `Sh_U(ℂ) = G(ℚ) \ (X × G(𝔸_f)) / K_f` (`cmHarrisComplexPoints`, one copy in the
uniformization of the complex PEL moduli space) is therefore the quotient of `Ball × G(𝔸_f)` by
the group `G(ℚ) × K_f` (`cmHarrisBallProjection`). For a division algebra this cover has free
slices (`hasFreeSlices_cmHarrisBallProjection`), so the equivariant de Rham complex of the
`Langlands.Sheaf.Equivariant.SmoothForm*` modules resolves the equivariant locally constant
functions by `c`-soft sheaves, and its global sections compute ordinary cohomology
(`cmHarrisDeRhamIso`).
-/

noncomputable section

open Topology Set

set_option autoImplicit false

set_option synthInstance.maxHeartbeats 400000
set_option quotPrecheck false

namespace Langlands.Shimura

section Archimedean

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "σ" => harrisArchimedeanInvolution (r + 1) I d
local notation "Gℝ" => HarrisRealGroup (r + 1) I d
local notation "G¹" => HarrisUnitaryGroup (r + 1) I d
local notation "K∞" => harrisKInfinity (r + 1) I d
local notation "ν" => AlgebraInvolution.multiplier (harrisArchimedeanInvolution (r + 1) I d)
local notation "j" => AlgebraInvolution.unitaryInclusion (harrisArchimedeanInvolution (r + 1) I d)
local notation "X" => Gℝ ⧸ K∞
local notation "X₁" => HarrisUnitaryDomain (r + 1) I d
local notation "s∞" => harrisSplitCentralScalar (r + 1) I d
local notation "root" => harrisAbsMultiplierRoot (r + 1) I d

variable (r I d) in
/-- Division by the positive square root of the absolute multiplier, `a ↦ a / √|ν(a)|`. -/
def harrisScalarNormalization : Gℝ →* Gℝ where
  toFun a := a * (s∞ (root a))⁻¹
  map_one' := by simp
  map_mul' a b := by
    have hc : Commute (s∞ (root a))⁻¹ (b * (s∞ (root b))⁻¹) :=
      (harrisSplitCentralScalar_commute (r + 1) I d (root a) _).inv_left
    simp only [map_mul, mul_inv_rev]
    calc a * b * ((s∞ (root b))⁻¹ * (s∞ (root a))⁻¹) =
        a * ((b * (s∞ (root b))⁻¹) * (s∞ (root a))⁻¹) := by simp only [mul_assoc]
      _ = a * ((s∞ (root a))⁻¹ * (b * (s∞ (root b))⁻¹)) := by rw [hc.eq]
      _ = _ := by simp only [mul_assoc]

omit [Fintype I] in
theorem harrisScalarNormalization_apply (a : Gℝ) :
    harrisScalarNormalization r I d a = a * (s∞ (root a))⁻¹ := rfl

variable (hpos : ∀ a : HarrisRealGroup (r + 1) I d,
  0 < (AlgebraInvolution.multiplier (harrisArchimedeanInvolution (r + 1) I d) a : ℝˣ).val)

omit [Fintype I] in
/-- Under the published rank alternative every real multiplier is positive. -/
theorem harrisMultiplier_pos_of_rank (hr : 3 ≤ r + 1 ∨ ∃ i : I, i ≠ d) (a : Gℝ) :
    0 < (ν a : ℝˣ).val :=
  harrisRealGroup_multiplier_positive (Nat.succ_pos r) hr a

omit [Fintype I] in
include hpos in
theorem harrisScalarNormalization_mem_ker (a : Gℝ) :
    harrisScalarNormalization r I d a ∈ (ν).ker := by
  change ν (a * (s∞ (root a))⁻¹) = 1
  have ha := hpos a
  have hroot : root a ^ 2 = ν a := by
    apply Units.ext
    change √|(ν a).val| ^ 2 = (ν a).val
    rw [abs_of_pos ha, Real.sq_sqrt ha.le]
  rw [map_mul, map_inv, harrisSplitCentralScalar_multiplier, hroot, mul_inv_cancel]

/-- For a real Harris group all of whose multipliers are positive, the homomorphism to the
norm-one group dividing an element by the real scalar `√ν(a)`. -/
def harrisNormOne : Gℝ →* G¹ :=
  (σ).unitaryEquivKernel.symm.toMonoidHom.comp
    ((harrisScalarNormalization r I d).codRestrict (ν).ker
      (harrisScalarNormalization_mem_ker hpos))

omit [Fintype I] in
theorem harrisNormOne_inclusion (a : Gℝ) :
    j (harrisNormOne hpos a) = a * (s∞ (root a))⁻¹ := by
  have he := congrArg Subtype.val ((σ).unitaryEquivKernel.apply_symm_apply
    ((harrisScalarNormalization r I d).codRestrict (ν).ker
      (harrisScalarNormalization_mem_ker hpos) a))
  exact he

omit [Fintype I] in
/-- The norm-one normalization acts on the similitude domain like the original element. -/
theorem harrisUnitaryDomainInclusion_harrisNormOne (a : Gℝ) (y : X₁) :
    harrisUnitaryDomainInclusion (harrisNormOne hpos a • y) =
      a • (harrisUnitaryDomainInclusion y : X) := by
  rw [harrisUnitaryDomainInclusion_smul, harrisNormOne_inclusion]
  induction y using QuotientGroup.induction_on with
  | H u =>
    change (QuotientGroup.mk (a * (s∞ (root a))⁻¹ * j u) : X) = QuotientGroup.mk (a * j u)
    have hc : Commute (s∞ (root a))⁻¹ (j u) :=
      (harrisSplitCentralScalar_commute (r + 1) I d (root a) _).inv_left
    rw [mul_assoc, hc.eq, ← mul_assoc,
      QuotientGroup.mk_mul_of_mem _ ((K∞).inv_mem (harrisSplitCentralScalar_mem (r + 1) I d _))]

@[simp]
theorem harrisUnitaryDomainHomeomorph_mk (g : G¹) :
    harrisUnitaryDomainHomeomorph (QuotientGroup.mk g : X₁) = g • harrisBallOrigin r :=
  rfl

/-- The identification of the norm-one domain with the ball is equivariant. -/
theorem harrisUnitaryDomainHomeomorph_smul (g : G¹) (y : X₁) :
    harrisUnitaryDomainHomeomorph (g • y) = g • harrisUnitaryDomainHomeomorph y := by
  induction y using QuotientGroup.induction_on with
  | H u =>
    change harrisUnitaryDomainHomeomorph (QuotientGroup.mk (g * u) : X₁) = _
    rw [harrisUnitaryDomainHomeomorph_mk, harrisUnitaryDomainHomeomorph_mk, mul_smul]

theorem harrisUnitaryDomainHomeomorph_symm_smul (g : G¹) (z : HarrisNegativeBall r) :
    (harrisUnitaryDomainHomeomorph (I := I) (d := d)).symm (g • z) =
      g • (harrisUnitaryDomainHomeomorph (I := I) (d := d)).symm z := by
  apply harrisUnitaryDomainHomeomorph.injective
  rw [Homeomorph.apply_symm_apply, harrisUnitaryDomainHomeomorph_smul,
    Homeomorph.apply_symm_apply]

variable (I d) in
/-- The point of the similitude domain represented by a point of the ball. -/
def harrisBallDomainMap (z : HarrisNegativeBall r) : X :=
  harrisUnitaryDomainInclusion (harrisUnitaryDomainHomeomorph.symm z : X₁)

theorem continuous_harrisBallDomainMap :
    Continuous (harrisBallDomainMap (r := r) I d) :=
  continuous_harrisUnitaryDomainInclusion.comp harrisUnitaryDomainHomeomorph.symm.continuous

theorem isOpenMap_harrisBallDomainMap :
    IsOpenMap (harrisBallDomainMap (r := r) I d) :=
  (isOpenMap_harrisUnitaryDomainInclusion (Nat.succ_pos r)).comp
    harrisUnitaryDomainHomeomorph.symm.isOpenMap

theorem harrisBallDomainMap_injective :
    Function.Injective (harrisBallDomainMap (r := r) I d) :=
  harrisUnitaryDomainInclusion_injective.comp harrisUnitaryDomainHomeomorph.symm.injective

include hpos in
theorem harrisBallDomainMap_surjective :
    Function.Surjective (harrisBallDomainMap (r := r) I d) := by
  intro x
  have hn : 0 < r + 1 := Nat.succ_pos r
  have hx : harrisPositiveCoset hn x = QuotientGroup.mk (1 : Gℝ) := by
    induction x using QuotientGroup.induction_on with
    | H a =>
      rw [harrisPositiveCoset_mk]
      apply QuotientGroup.eq.mpr
      change 0 < (ν (a⁻¹ * 1) : ℝˣ).val
      exact hpos _
  obtain ⟨y, hy⟩ := exists_harrisUnitaryDomain_translate hn 1 hx
  refine ⟨harrisUnitaryDomainHomeomorph y, ?_⟩
  rw [harrisBallDomainMap, Homeomorph.symm_apply_apply, ← hy, one_smul]

include hpos in
/-- When every real multiplier is positive, the ball is homeomorphic to the similitude
domain. -/
def harrisBallDomainHomeomorph : HarrisNegativeBall r ≃ₜ X :=
  Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective (harrisBallDomainMap I d)
      ⟨harrisBallDomainMap_injective, harrisBallDomainMap_surjective hpos⟩)
    continuous_harrisBallDomainMap isOpenMap_harrisBallDomainMap

theorem harrisBallDomainHomeomorph_apply (z : HarrisNegativeBall r) :
    harrisBallDomainHomeomorph hpos z = harrisBallDomainMap I d z :=
  rfl

/-- The ball identification intertwines the normalized action with the similitude action. -/
theorem harrisBallDomainMap_smul (a : Gℝ) (z : HarrisNegativeBall r) :
    harrisBallDomainMap I d (harrisNormOne hpos a • z) = a • harrisBallDomainMap I d z := by
  rw [harrisBallDomainMap, harrisUnitaryDomainHomeomorph_symm_smul,
    harrisUnitaryDomainInclusion_harrisNormOne]
  rfl

end Archimedean

namespace PEL.HarrisTaylorCMWeilLevel

open _root_.CategoryTheory _root_.CategoryTheory.Limits NumberField _root_.Algebra
  Langlands.Sheaf.Equivariant SmoothFormDescent SmoothFormComplex SmoothFormExactness
  SmoothFormCutoffs Langlands.Cohomology.TopologicalDerivedSections
  Langlands.Cohomology.AcyclicResolution Langlands.Cohomology.ExactBaseChange
open scoped Classical

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  (U : SmallCMLevel D)

local notation "Gℝ" => HarrisRealGroup (r + 1) (E →+* ℝ) C.distinguished
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "Γ" => D.rationalInvolution.similitudes
local notation "ιf" => D.rationalInvolution.finiteAdelicDiagonal
local notation "Kf" => (CompactOpenLevel.inverseOpposite U.obj).subgroup
local notation "X" => Gℝ ⧸ harrisKInfinity (r + 1) (E →+* ℝ) C.distinguished
local notation "X₁" => HarrisUnitaryDomain (r + 1) (E →+* ℝ) C.distinguished
local notation "π" => cmHarrisComplexProjection D C U
local notation "φ" => harrisBallDomainMap (r := r) (E →+* ℝ) C.distinguished
local notation "Ball" => harrisNegativeBallSet r

omit [IsScalarTower E F A] in
theorem cmHarrisComplexProjection_mul_level (x : C.Domain × Gf) (k : Gf) (hk : k ∈ Kf) :
    cmHarrisComplexProjection D C U (x.1, x.2 * k) = cmHarrisComplexProjection D C U x := by
  symm
  exact (LevelSpace.mk_eq_mk (ι := ιf) Kf _ _).mpr
    ⟨1, k, hk, (one_smul Γ _).symm, by rw [map_one, one_mul]⟩

/-- The group `G(ℚ) × K_f` whose action on `X × G(𝔸_f)` has quotient `Sh_U(ℂ)`. -/
abbrev CMHarrisCoverGroup : Type := Γ × Kf

/-- The action `(γ, k) • g = γ g k⁻¹` of `G(ℚ) × K_f` on `G(𝔸_f)`. -/
instance cmHarrisCoverGroupMulAction : MulAction (CMHarrisCoverGroup D U) Gf where
  smul x g := ιf x.1 * g * (x.2 : Gf)⁻¹
  one_smul g := by
    change ιf 1 * g * ((1 : Kf) : Gf)⁻¹ = g
    rw [map_one, OneMemClass.coe_one, inv_one, one_mul, mul_one]
  mul_smul x y g := by
    change ιf (x.1 * y.1) * g * ((x.2 * y.2 : Kf) : Gf)⁻¹ =
      ιf x.1 * (ιf y.1 * g * (y.2 : Gf)⁻¹) * (x.2 : Gf)⁻¹
    simp only [map_mul, Subgroup.coe_mul, mul_inv_rev, mul_assoc]

omit [IsScalarTower E F A] in
theorem cmHarrisCoverGroup_smul_def (x : CMHarrisCoverGroup D U) (g : Gf) :
    x • g = ιf x.1 * g * (x.2 : Gf)⁻¹ :=
  rfl

instance : ContinuousConstSMul (CMHarrisCoverGroup D U) Gf where
  continuous_const_smul _ := (continuous_const.mul continuous_id).mul continuous_const

variable (hpos : ∀ a : HarrisRealGroup (r + 1) (E →+* ℝ) C.distinguished,
  0 < (AlgebraInvolution.multiplier
    (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished) a : ℝˣ).val)

/-- The action of `G(ℚ) × K_f` on the ambient space of the ball: `(γ, k)` acts by the ball map
of the norm-one normalization of the archimedean image of `γ`. -/
def cmHarrisCoverAction (x : CMHarrisCoverGroup D U) : (Fin r → ℂ) → (Fin r → ℂ) :=
  harrisBallMap (harrisNormOne hpos (C.rationalMap x.1))

omit [IsScalarTower E F A] in
theorem cmHarrisCoverAction_val (x : CMHarrisCoverGroup D U) (z : HarrisNegativeBall r) :
    cmHarrisCoverAction D C U hpos x z.val = (harrisNormOne hpos (C.rationalMap x.1) • z).val :=
  rfl

omit [IsScalarTower E F A] in
theorem isSmoothAction_cmHarrisCoverAction :
    IsSmoothAction Ball (cmHarrisCoverAction D C U hpos) where
  mapsTo x z hz := (harrisNormOne hpos (C.rationalMap x.1) • (⟨z, hz⟩ : HarrisNegativeBall r)).2
  one z hz := by
    change (harrisNormOne hpos (C.rationalMap (1 : CMHarrisCoverGroup D U).1) •
      (⟨z, hz⟩ : HarrisNegativeBall r)).val = z
    rw [Prod.fst_one, map_one, map_one, one_smul]
  mul x y z hz := by
    change (harrisNormOne hpos (C.rationalMap (x * y).1) • (⟨z, hz⟩ : HarrisNegativeBall r)).val =
      harrisBallMap _
        (harrisNormOne hpos (C.rationalMap y.1) • (⟨z, hz⟩ : HarrisNegativeBall r)).val
    rw [harrisBallMap_val, Prod.fst_mul, map_mul, map_mul, mul_smul]
  smooth _ := contDiffOn_harrisBallMap _

omit [IsScalarTower E F A] in
theorem cmHarrisCoverAction_eq_self (x : CMHarrisCoverGroup D U) (hx : x.1 = 1) {z : Fin r → ℂ}
    (hz : z ∈ Ball) : cmHarrisCoverAction D C U hpos x z = z := by
  change (harrisNormOne hpos (C.rationalMap x.1) • (⟨z, hz⟩ : HarrisNegativeBall r)).val = z
  rw [hx, map_one, map_one, one_smul]

omit [IsScalarTower E F A] in
/-- The labelled pairs of the cover action: `y = (γ, k) • x`. -/
theorem cmHarrisCover_actRel_iff (x : CMHarrisCoverGroup D U) (p q : Space Ball Gf) :
    actRel (cmHarrisCoverAction D C U hpos) x p q ↔
      q.1 = harrisNormOne hpos (C.rationalMap x.1) • p.1 ∧ q.2 = ιf x.1 * p.2 * (x.2 : Gf)⁻¹ := by
  have hact := isSmoothAction_cmHarrisCoverAction D C U hpos
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨Subtype.ext ?_, h₂⟩
    change q.1.1 = cmHarrisCoverAction D C U hpos x p.1.1
    change p.1.1 = cmHarrisCoverAction D C U hpos x⁻¹ q.1.1 at h₁
    rw [h₁, ← hact.mul _ _ _ q.1.2, mul_inv_cancel, hact.one _ q.1.2]
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, h₂⟩
    change p.1.1 = cmHarrisCoverAction D C U hpos x⁻¹ q.1.1
    have h₁' : q.1.1 = cmHarrisCoverAction D C U hpos x p.1.1 := congrArg Subtype.val h₁
    rw [h₁', ← hact.mul _ _ _ p.1.2, inv_mul_cancel, hact.one _ p.1.2]

/-- The map `(z, g) ↦ [φ(z), g]` from the ball cover to the double quotient `Sh_U(ℂ)`. -/
def cmHarrisBallProjection : Space Ball Gf ⟶ cmHarrisComplexPoints D C U :=
  TopCat.ofHom ⟨fun x => cmHarrisComplexProjection D C U (show C.Domain from φ x.1, x.2),
    (continuous_cmHarrisComplexProjection D C U).comp
      ((continuous_harrisBallDomainMap.comp continuous_fst).prodMk continuous_snd)⟩

omit [IsScalarTower E F A] in
theorem cmHarrisBallProjection_apply (x : Space Ball Gf) :
    cmHarrisBallProjection D C U x =
      cmHarrisComplexProjection D C U (show C.Domain from φ x.1, x.2) :=
  rfl

omit [IsScalarTower E F A] in
theorem cmHarrisBallProjection_rel (x : CMHarrisCoverGroup D U) (p q : Space Ball Gf)
    (h : actRel (cmHarrisCoverAction D C U hpos) x p q) :
    cmHarrisBallProjection D C U p = cmHarrisBallProjection D C U q := by
  obtain ⟨h₁, h₂⟩ := (cmHarrisCover_actRel_iff D C U hpos x p q).mp h
  rw [cmHarrisBallProjection_apply, cmHarrisBallProjection_apply]
  apply (LevelSpace.mk_eq_mk (ι := ιf) Kf _ _).mpr
  refine ⟨x.1, (x.2 : Gf)⁻¹, (Kf).inv_mem x.2.property, ?_, h₂⟩
  change φ q.1 = C.rationalMap x.1 • φ p.1
  rw [h₁, harrisBallDomainMap_smul hpos]

omit [IsScalarTower E F A] in
theorem cmHarrisBallProjection_orbit (p q : Space Ball Gf)
    (h : cmHarrisBallProjection D C U p = cmHarrisBallProjection D C U q) :
    ∃ x : CMHarrisCoverGroup D U, actRel (cmHarrisCoverAction D C U hpos) x p q := by
  obtain ⟨γ, k, hk, h₁, h₂⟩ := (LevelSpace.mk_eq_mk (ι := ιf) Kf _ _).mp h
  refine ⟨(γ, ⟨k, hk⟩⁻¹), (cmHarrisCover_actRel_iff D C U hpos _ p q).mpr ⟨?_, ?_⟩⟩
  · apply harrisBallDomainMap_injective (I := E →+* ℝ) (d := C.distinguished)
    change φ q.1 = C.rationalMap γ • φ p.1 at h₁
    rw [h₁, harrisBallDomainMap_smul hpos]
  · rw [h₂, InvMemClass.coe_inv, inv_inv]

omit [IsScalarTower E F A] in
theorem isOpenMap_cmHarrisBallProjection : IsOpenMap (cmHarrisBallProjection D C U) :=
  (isOpenMap_cmHarrisComplexProjection D C U).comp
    (isOpenMap_harrisBallDomainMap.prodMap IsOpenMap.id)

omit [IsScalarTower E F A] in
include hpos in
theorem cmHarrisBallProjection_surjective :
    Function.Surjective (cmHarrisBallProjection D C U) := by
  intro y
  obtain ⟨⟨x, g⟩, rfl⟩ := Quotient.exists_rep y
  obtain ⟨z, hz⟩ := harrisBallDomainMap_surjective hpos (show X from x)
  exact ⟨(z, g), by rw [cmHarrisBallProjection_apply]; exact congrArg (fun w => π (w, g)) hz⟩

omit [IsScalarTower E F A] in
theorem cmHarrisBallProjection_mul_level (z : HarrisNegativeBall r) (g k : Gf) (hk : k ∈ Kf) :
    cmHarrisBallProjection D C U ((z, g * k) : Space Ball Gf) =
      cmHarrisBallProjection D C U ((z, g) : Space Ball Gf) :=
  cmHarrisComplexProjection_mul_level D C U (show C.Domain from φ z, g) k hk

section Slices

variable (S : CMHarrisCompactComponents D C U)

include S in
omit [IsScalarTower E F A] in
theorem t2Space_cmHarrisComplexPoints : T2Space (cmHarrisComplexPoints D C U) := by
  have (a : S.index) := (cmHarrisComponentQuotient_compact_t2 D C U S a).2
  exact S.chart.symm.isEmbedding.t2Space

variable {Vc : Type} [NormedAddCommGroup Vc] [NormedSpace ℂ Vc]
  (ρF : D.rationalInvolution.similitudes →* (Vc →L[ℂ] Vc))

/-- The coefficient action of `G(ℚ) × K_f`, through its rational component. -/
abbrev cmHarrisCoverCoefficient : CMHarrisCoverGroup D U →* (Vc →L[ℂ] Vc) :=
  ρF.comp (MonoidHom.fst _ _)

include S in
/-- The ball cover has free slices: every point of `Sh_U(ℂ)` has arbitrarily small
neighbourhoods whose preimages are the translates of a product of a small ball with a coset
`g K_f`, on which only elements with trivial rational component identify points. -/
theorem hasFreeSlices_cmHarrisBallProjection :
    HasFreeSlices (cmHarrisCoverAction D C U hpos) (cmHarrisCoverCoefficient D U ρF)
      (cmHarrisBallProjection D C U) := by
  let p := cmHarrisBallProjection D C U
  intro V y hy
  obtain ⟨⟨a, q⟩, rfl⟩ := S.chart.surjective y
  obtain ⟨y', rfl⟩ := Quotient.exists_rep q
  set t := S.archimedean a
  set g := S.finiteAdelic a
  obtain ⟨N, hN, hNd⟩ := (isQuotientCoveringMap_cmHarrisComponent D C U S a).disjoint y'
  obtain ⟨N', hN'N, hN'o, hy'N'⟩ := mem_nhds_iff.mp hN
  let OX : Set X := (fun w => t • (harrisUnitaryDomainInclusion w : X)) '' N'
  have hOX : IsOpen OX := ((isOpenMap_smul (α := X) t).comp
    (isOpenMap_harrisUnitaryDomainInclusion (Nat.succ_pos r))) _ hN'o
  obtain ⟨z₀, hz₀⟩ := harrisBallDomainMap_surjective hpos
    (t • (harrisUnitaryDomainInclusion y' : X))
  have hpz₀ : p ((z₀, g) : Space Ball Gf) = S.chart ⟨a, Quotient.mk'' y'⟩ := by
    rw [S.chart_apply, cmHarrisComponentProjection_mk]
    change π (show C.Domain from φ z₀, g) =
      π (show C.Domain from t • (harrisUnitaryDomainInclusion y' : X), g)
    rw [hz₀]
  let P : Set (HarrisNegativeBall r) :=
    {z | φ z ∈ OX ∧ p ((z, g) : Space Ball Gf) ∈ V}
  have hP : IsOpen P := (hOX.preimage continuous_harrisBallDomainMap).inter
    (V.isOpen.preimage (p.hom.continuous.comp (continuous_id.prodMk continuous_const)))
  have hB₀ : IsOpen (Subtype.val '' P : Set (Fin r → ℂ)) :=
    (isOpen_harrisNegativeBallSet r).isOpenMap_subtype_val _ hP
  have hz₀P : z₀ ∈ P := ⟨⟨y', hy'N', hz₀.symm⟩, by rw [hpz₀]; exact hy⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB₀ z₀.val ⟨z₀, hz₀P, rfl⟩
  let B : Set (Fin r → ℂ) := Metric.ball z₀.val ε
  let Sg : Set Gf := (fun k => g * k) '' (Kf : Set Gf)
  have hSg : IsOpen Sg := (Homeomorph.mulLeft g).isOpenMap _
    (CompactOpenLevel.inverseOpposite U.obj).openSubgroup.isOpen
  let box : Set (Space Ball Gf) := {x | x.1.val ∈ B ∧ x.2 ∈ Sg}
  have hbox : IsOpen box :=
    (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (hSg.preimage continuous_snd)
  have hBP {z : HarrisNegativeBall r} (hz : z.val ∈ B) : z ∈ P := by
    obtain ⟨z', hz'P, hz'⟩ := hball hz
    rwa [← Subtype.ext hz']
  -- the image of the box lies in `V`
  have hpbox {x : Space Ball Gf} (hx : x ∈ box) : p x ∈ V := by
    obtain ⟨k, hk, hxk⟩ := hx.2
    have he : x = ((x.1, g * k) : Space Ball Gf) := Prod.ext rfl hxk.symm
    rw [he, cmHarrisBallProjection_mul_level D C U _ _ _ hk]
    exact (hBP hx.1).2
  let W : TopologicalSpace.Opens (cmHarrisComplexPoints D C U) :=
    ⟨p '' box, isOpenMap_cmHarrisBallProjection D C U _ hbox⟩
  refine ⟨W, ?_, ?_, B, Sg, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hpbox hx
  · exact ⟨((z₀, g) : Space Ball Gf), ⟨Metric.mem_ball_self hε, 1, (Kf).one_mem, mul_one g⟩, hpz₀⟩
  refine
    { isOpen_left := Metric.isOpen_ball
      convex_left := convex_ball _ _
      subset_left := fun z hz => by
        obtain ⟨z', -, hz'⟩ := hball hz
        rw [← hz']
        exact z'.2
      isOpen_right := hSg
      mem := fun γ σ x hσB hσS hσx =>
        ⟨σ, ⟨hσB, hσS⟩, cmHarrisBallProjection_rel D C U hpos γ σ x hσx⟩
      cover := fun x hx => by
        obtain ⟨σ, hσ, hσx⟩ := hx
        obtain ⟨γ, hγ⟩ := cmHarrisBallProjection_orbit D C U hpos σ x hσx
        exact ⟨γ, σ, hσ.1, hσ.2, hγ⟩
      free := ?_
      vertical := ?_ }
  · rintro ⟨γ, k⟩ σ σ' hσB hσS hσ'B hσ'S hrel
    obtain ⟨h₁, h₂⟩ := (cmHarrisCover_actRel_iff D C U hpos _ σ σ').mp hrel
    obtain ⟨k₁, hk₁, hσk⟩ := hσS
    obtain ⟨k₂, hk₂, hσ'k⟩ := hσ'S
    obtain ⟨w₁, hw₁, hw₁e⟩ := (hBP hσB).1
    obtain ⟨w₂, hw₂, hw₂e⟩ := (hBP hσ'B).1
    have hreal : t • (harrisUnitaryDomainInclusion w₂ : X) =
        C.rationalMap γ • (t • (harrisUnitaryDomainInclusion w₁ : X)) := by
      change t • (harrisUnitaryDomainInclusion w₂ : X) = φ σ'.1 at hw₂e
      change t • (harrisUnitaryDomainInclusion w₁ : X) = φ σ.1 at hw₁e
      rw [hw₂e, hw₁e, h₁, harrisBallDomainMap_smul hpos]
    have hfin : g⁻¹ * ιf γ * g ∈ Kf := by
      have e : g⁻¹ * ιf γ * g = k₂ * (k : Gf) * k₁⁻¹ := by
        have h₂' : g * k₂ = ιf γ * (g * k₁) * (k : Gf)⁻¹ := by
          have e₁ : g * k₁ = σ.2 := hσk
          have e₂ : g * k₂ = σ'.2 := hσ'k
          rw [e₁, e₂]
          exact h₂
        calc g⁻¹ * ιf γ * g = g⁻¹ * (ιf γ * (g * k₁) * (k : Gf)⁻¹) * (k : Gf) * k₁⁻¹ := by group
          _ = k₂ * (k : Gf) * k₁⁻¹ := by rw [← h₂']; group
      rw [e]
      exact (Kf).mul_mem ((Kf).mul_mem hk₂ k.property) ((Kf).inv_mem hk₁)
    obtain ⟨η, hηγ, hw⟩ := cmHarrisComponentSlice_relation D C U t g w₁ w₂ γ hfin hreal
    have hη1 : cmHarrisRationalComponentEquiv D C U t g η = 1 :=
      hNd _ ⟨w₂, ⟨w₁, hN'N hw₁, hw.symm⟩, hN'N hw₂⟩
    have hγ1 : γ = 1 := by
      have hη := congrArg Subtype.val ((MulEquiv.map_eq_one_iff _).mp hη1)
      rw [hηγ] at hη
      exact hη
    subst hγ1
    refine ⟨map_one ρF, fun z hz => ?_⟩
    obtain ⟨z', -, hz'⟩ := hball hz
    exact cmHarrisCoverAction_eq_self D C U hpos _ rfl (hz' ▸ z'.2)
  · rintro σ σ' he hσB ⟨k₁, hk₁, hσk⟩ ⟨k₂, hk₂, hσ'k⟩
    refine ⟨(1, ⟨k₂, hk₂⟩⁻¹ * ⟨k₁, hk₁⟩),
      (cmHarrisCover_actRel_iff D C U hpos _ σ σ').mpr ⟨?_, ?_⟩⟩
    · rw [← he]
      change σ.1 = harrisNormOne hpos (C.rationalMap 1) • σ.1
      rw [map_one, map_one, one_smul]
    · change σ'.2 = ιf 1 * σ.2 * ((⟨k₂, hk₂⟩⁻¹ * ⟨k₁, hk₁⟩ : Kf) : Gf)⁻¹
      rw [← hσk, ← hσ'k, map_one, one_mul, Subgroup.coe_mul, InvMemClass.coe_inv]
      group

variable (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)

/-- The sheaf on `Sh_U(ℂ)` of `Vc`-valued smooth `q`-forms on the ball cover, equivariant for
`G(ℚ) × K_f` acting through the ball action and the coefficient action. -/
abbrev cmHarrisFormSheaf (q : ℕ) : TopCat.Sheaf (ModuleCat.{0} ℂ) (cmHarrisComplexPoints D C U) :=
  formSheaf (isOpen_harrisNegativeBallSet r) (cmHarrisBallProjection D C U)
    (actInv (cmHarrisCoverAction D C U hpos)) (actCoeff (cmHarrisCoverCoefficient D U ρF))
    (actRT (CMHarrisCoverGroup D U) Gf) (cmHarrisBallProjection_rel D C U hpos) q

/-- The sheaf on `Sh_U(ℂ)` of equivariant `Vc`-valued locally constant functions on the ball
cover. -/
abbrev cmHarrisLocallyConstantSheaf :
    TopCat.Sheaf (ModuleCat.{0} ℂ) (cmHarrisComplexPoints D C U) :=
  locallyConstantSheaf (cmHarrisBallProjection D C U)
    (actInv (cmHarrisCoverAction D C U hpos)) (actCoeff (cmHarrisCoverCoefficient D U ρF))
    (actRT (CMHarrisCoverGroup D U) Gf) (cmHarrisBallProjection_rel D C U hpos)

/-- The de Rham complex of equivariant smooth forms on the ball cover of `Sh_U(ℂ)`. -/
abbrev cmHarrisFormComplex :
    CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℂ) (cmHarrisComplexPoints D C U)) ℕ :=
  formComplex (isOpen_harrisNegativeBallSet r) (cmHarrisBallProjection D C U)
    (actInv (cmHarrisCoverAction D C U hpos)) (actCoeff (cmHarrisCoverCoefficient D U ρF))
    (actRT (CMHarrisCoverGroup D U) Gf) (cmHarrisBallProjection_rel D C U hpos)
    (fun γ => (isSmoothAction_cmHarrisCoverAction D C U hpos).smooth γ⁻¹)

/-- The augmentation of the de Rham complex of the ball cover by the equivariant locally
constant functions. -/
abbrev cmHarrisFormResolution :
    (CochainComplex.single₀ _).obj (cmHarrisLocallyConstantSheaf D C U hpos ρF) ⟶
      cmHarrisFormComplex D C U hpos ρF :=
  resolution (isOpen_harrisNegativeBallSet r) (cmHarrisBallProjection D C U)
    (actInv (cmHarrisCoverAction D C U hpos)) (actCoeff (cmHarrisCoverCoefficient D U ρF))
    (actRT (CMHarrisCoverGroup D U) Gf) (cmHarrisBallProjection_rel D C U hpos)
    (fun γ => (isSmoothAction_cmHarrisCoverAction D C U hpos).smooth γ⁻¹)

include hdiv in
/-- For a division algebra, the equivariant de Rham complex of the ball cover resolves the
equivariant locally constant functions. -/
theorem quasiIso_cmHarrisFormResolution [CompleteSpace Vc] :
    QuasiIso (cmHarrisFormResolution D C U hpos ρF) := by
  obtain ⟨S⟩ := cmHarrisCompactComponents D C U hdiv
  exact quasiIso_resolution (isSmoothAction_cmHarrisCoverAction D C U hpos)
    (cmHarrisCoverCoefficient D U ρF) (isOpen_harrisNegativeBallSet r)
    (cmHarrisBallProjection D C U) (cmHarrisBallProjection_rel D C U hpos)
    (hasFreeSlices_cmHarrisBallProjection D C U hpos S ρF)

include hdiv in
/-- For a division algebra, the sheaves of equivariant smooth forms on `Sh_U(ℂ)` are
`c`-soft. -/
theorem isCSoft_cmHarrisFormSheaf (q : ℕ) :
    Langlands.Sheaf.CompactSoft.IsCSoft (cmHarrisFormSheaf D C U hpos ρF q) := by
  obtain ⟨S⟩ := cmHarrisCompactComponents D C U hdiv
  have := t2Space_cmHarrisComplexPoints D C U S
  exact isCSoft_formSheaf_of_hasFreeSlices (isSmoothAction_cmHarrisCoverAction D C U hpos)
    (cmHarrisCoverCoefficient D U ρF) (isOpen_harrisNegativeBallSet r)
    (cmHarrisBallProjection D C U) (cmHarrisBallProjection_rel D C U hpos)
    (cmHarrisBallProjection_orbit D C U hpos) (isOpenMap_cmHarrisBallProjection D C U)
    (cmHarrisBallProjection_surjective D C U hpos)
    (hasFreeSlices_cmHarrisBallProjection D C U hpos S ρF) q

include hdiv in
/-- For a division algebra, the sheaves of equivariant smooth forms on `Sh_U(ℂ)` have no
ordinary cohomology in positive degrees. -/
theorem isZero_ordinaryCohomology_cmHarrisFormSheaf (q n : ℕ) :
    IsZero ((ordinaryCohomology (cmHarrisComplexPoints D C U) ℂ (n + 1)).obj
      (cmHarrisFormSheaf D C U hpos ρF q)) := by
  obtain ⟨S⟩ := cmHarrisCompactComponents D C U hdiv
  have := t2Space_cmHarrisComplexPoints D C U S
  have := compactSpace_cmHarrisComplexPoints D C U hdiv
  exact isZero_ordinaryCohomology_of_isCSoft _ (isCSoft_cmHarrisFormSheaf D C U hpos ρF hdiv q) n

include hdiv in
/-- For a division algebra, the comparison map from the cohomology of the global equivariant
de Rham complex to the ordinary cohomology of the equivariant locally constant sheaf is
invertible. -/
theorem isIso_resolutionComparison_cmHarrisFormResolution [CompleteSpace Vc] (n : ℕ) :
    haveI := quasiIso_cmHarrisFormResolution D C U hpos ρF hdiv
    IsIso (resolutionComparison
      (Langlands.Sheaf.CompactSupport.globalSections ℂ (cmHarrisComplexPoints D C U))
      (cmHarrisFormResolution D C U hpos ρF) n) := by
  have := quasiIso_cmHarrisFormResolution D C U hpos ρF hdiv
  exact isIso_resolutionComparison_of_acyclic
    (Langlands.Sheaf.CompactSupport.globalSections ℂ (cmHarrisComplexPoints D C U))
    (cmHarrisFormResolution D C U hpos ρF)
    (fun i k => isZero_ordinaryCohomology_cmHarrisFormSheaf D C U hpos ρF hdiv i k) n

/-- For a division algebra, the de Rham isomorphism of `Sh_U(ℂ)`: the cohomology of the complex
of global equivariant smooth forms on the ball cover is the ordinary cohomology of the sheaf of
equivariant locally constant functions. -/
def cmHarrisDeRhamIso [CompleteSpace Vc] (n : ℕ) :
    ((Langlands.Sheaf.CompactSupport.globalSections ℂ
        (cmHarrisComplexPoints D C U)).mapHomologicalComplex _ ⋙
          HomologicalComplex.homologyFunctor _ _ n).obj (cmHarrisFormComplex D C U hpos ρF) ≅
      (ordinaryCohomology (cmHarrisComplexPoints D C U) ℂ n).obj
        (cmHarrisLocallyConstantSheaf D C U hpos ρF) :=
  @asIso _ _ _ _ _ (isIso_resolutionComparison_cmHarrisFormResolution D C U hpos ρF hdiv n)

end Slices

end PEL.HarrisTaylorCMWeilLevel

end Langlands.Shimura
