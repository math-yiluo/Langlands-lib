import Langlands.Shimura.PEL.HarrisPacketCohomologyReduction
import Langlands.Shimura.Unitary.HarrisUnitaryRelativeCohomology
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction
import Langlands.Shimura.Unitary.SimilitudePairChart
import Langlands.Representation.Archimedean.Kostant.Center

/-! # Unitary-pair comparison for Harris summand cohomology -/

noncomputable section

open Algebra NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "φ" => D.complexLieChartEquiv C
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "Pₐ" => D.archimedeanPair C
local notation "Pₘ" => harrisPair n I d
local notation "Q" => harrisUnitaryStabilizerPair n I d
local notation "ιₘ" => harrisUnitaryPairInclusion n I d
local notation "pₘ" => harrisUnitaryPairProjection n I d (Nat.zero_lt_of_lt C.rank_gt_one)
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Z" => (φ).symm (harrisSplitCentralLieGenerator n I)

private theorem chart_mem_compactLie (X : D.complexLieAlgebra) :
    φ X ∈ (Pₘ).kAlgebra ↔ X ∈ (Pₐ).kAlgebra := by
  change φ X ∈ harrisKAlgebra n I d ↔ X ∈ D.complexArchimedeanCentralizerLie C
  rw [← D.complexLieChartEquiv_map_centralizer C]
  constructor
  · rintro ⟨Y, hY, he⟩
    exact (φ).injective he ▸ hY
  · exact fun h => ⟨X, h, rfl⟩

/-- Inclusion of the unitary pair in the actual archimedean pair via the matrix chart. -/
def harrisPacketUnitaryPairInclusion : (Q).RelativePairHom Pₐ where
  groupHom := (κ).symm.toMonoidHom.comp (ιₘ).groupHom
  lieHom := (φ).symm.toLieHom.comp (ιₘ).lieHom
  map_kAlgebra X hX := (chart_mem_compactLie D C _).mp
    (by simpa only [LieHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply]
      using (ιₘ).map_kAlgebra X hX)
  map_ad k X := by
    apply (φ).injective
    simp only [LieHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [D.complexLieChartEquiv_archimedeanAdjoint C, MulEquiv.apply_symm_apply,
      LieEquiv.apply_symm_apply]
    exact (ιₘ).map_ad k X

private def harrisPacketUnitaryPairProjection : (Pₐ).RelativePairHom Q where
  groupHom := (pₘ).groupHom.comp (κ).toMonoidHom
  lieHom := (pₘ).lieHom.comp (φ).toLieHom
  map_kAlgebra X hX := (pₘ).map_kAlgebra (φ X) ((chart_mem_compactLie D C X).mpr hX)
  map_ad k X := by
    change (pₘ).lieHom (φ ((Pₐ).ad k X)) =
      (Q).ad ((pₘ).groupHom (κ k)) ((pₘ).lieHom (φ X))
    rw [D.complexLieChartEquiv_archimedeanAdjoint C]
    exact (pₘ).map_ad (κ k) (φ X)

local notation "ι" => harrisPacketUnitaryPairInclusion D C
local notation "p" => harrisPacketUnitaryPairProjection D C

private theorem chart_positiveScalar (r : positiveRealScalars) :
    κ (z r) = ⟨harrisSplitCentralScalar n I d r.val, harrisSplitCentralScalar_mem n I d r.val⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact (D.realMatrixEquiv C).commutes (r.val : ℝ)
  · rfl

private theorem sub_unitaryProjection_eq_smul (X : D.complexLieAlgebra) :
    X - (ι).lieHom ((p).lieHom X) = ((φ X).factor / 2) • Z := by
  apply (φ).injective
  simp only [LieEquiv.coe_toLieHom]
  rw [map_sub, map_smul, LieEquiv.apply_symm_apply]
  change φ X - φ ((φ).symm ((ιₘ).lieHom ((pₘ).lieHom (φ X)))) = _
  rw [LieEquiv.apply_symm_apply]
  exact harrisLie_sub_unitaryProjection n I (φ X)

private theorem lie_splitScalar_eq_zero (X : D.complexLieAlgebra) : ⁅X, Z⁆ = 0 := by
  apply (φ).injective
  simp only [LieEquiv.coe_toLieHom]
  rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_zero, Ring.lie_def]
  apply HarrisLieAlgebra.ext
  · change (φ X).factor * 2 - 2 * (φ X).factor = 0
    rw [mul_comm (φ X).factor, sub_self]
  · change (φ X).matrices * 1 - 1 * (φ X).matrices = 0
    rw [mul_one, one_mul, sub_self]

private theorem splitScalar_mem_envelopingCenter :
    UniversalEnvelopingAlgebra.ι ℂ Z ∈
      Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra) := by
  apply Kostant.mem_center_of_commute
  intro X
  have h := (UniversalEnvelopingAlgebra.ι ℂ).map_lie X Z
  rw [lie_splitScalar_eq_zero D C, map_zero, Ring.lie_def] at h
  exact sub_eq_zero.mp h.symm

private def cohomologyEquivOfTrivialSplitScalar {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (D.archimedeanCentralizer C) V)
    (π : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    {ρ' : Representation ℂ (harrisUnitaryCompact n I d) V}
    {π' : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hρ' : ∀ k, ρ' k = ρ ((ι).groupHom k))
    (hπ' : ∀ X, π' X = π ((ι).lieHom X))
    (hρ : ∀ r : positiveRealScalars, ρ (z r) = 1) (hπ : π Z = 0) (i : ℕ) :
    (Pₐ).cohomology ρ π i ≃ₗ[ℂ] (Q).cohomology ρ' π' i := by
  refine cohomologyEquivOfSplitProjection p ?_ ?_ ι hρ' hπ' ?_ ?_ i
  · intro k
    let r := harrisAbsMultiplierRoot n I d (κ k).val
    let rpos : positiveRealScalars := ⟨r, Real.sqrt_pos.2 (abs_pos.2 (Units.ne_zero _))⟩
    have h : (ι).groupHom ((p).groupHom k) * z rpos = k := by
      apply (κ).injective
      rw [_root_.map_mul, chart_positiveScalar D C]
      change κ ((κ).symm ((ιₘ).groupHom ((pₘ).groupHom (κ k)))) * _ = κ k
      rw [MulEquiv.apply_symm_apply]
      exact harrisKInfinity_compact_mul_scalar n I d (Nat.zero_lt_of_lt C.rank_gt_one) (κ k)
    have he := congrArg ρ h
    rw [_root_.map_mul, hρ rpos, mul_one] at he
    exact he.symm.trans (hρ' _).symm
  · intro X
    have h := congrArg π (sub_unitaryProjection_eq_smul D C X)
    rw [map_sub, map_smul, hπ, smul_zero] at h
    exact (sub_eq_zero.mp h).trans (hπ' _).symm
  · intro X
    change (pₘ).lieHom (φ ((φ).symm ((ιₘ).lieHom X))) = X
    rw [LieEquiv.apply_symm_apply]
    exact harrisUnitaryLieProjection_inclusion n I X
  · intro X
    rw [sub_unitaryProjection_eq_smul]
    apply (Pₐ).kAlgebra.smul_mem
    apply (chart_mem_compactLie D C _).mp
    rw [LieEquiv.apply_symm_apply]
    change (1 : Matrix (Fin n) (Fin n) ℂ) * _ = _ * 1
    rw [one_mul, mul_one]

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  (P : RealRepresentation.{u,v,w,h} D C)
  (S : Submodule ℂ P.finitePart.toSubmodule)
  (hK : ∀ k : D.archimedeanCentralizer C, ∀ x ∈ S, P.compactAction k x ∈ S)
  (hL : ∀ X : D.complexLieAlgebra, ∀ x ∈ S, P.lie X x ∈ S)

local notation "κS" => restrictCompactAction P.compactAction S hK
local notation "πS" => restrictLieAction P.lie S hL
local notation "κξ" => D.coefficientKRepresentation C ρ
local notation "πξ" => D.coefficientLie ρ
local notation "T" => ↥S ⊗[ℂ] (ℂ ⊗[L] W)

private theorem tensor_positiveScalar_eq_one (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (hPχ : HasCentralCharacter σ P.linearAction χ⁻¹) (r : positiveRealScalars) :
    ((κS).tprod κξ) (z r) = 1 := by
  apply TensorProduct.ext'
  intro s v
  simp only [Representation.tprod_apply, TensorProduct.map_tmul, Module.End.one_apply]
  let t := scalarCentral σ r.val
  have hs : κS (z r) s = ((χ t : ℂ)⁻¹) • s := by
    apply Subtype.ext
    apply Subtype.ext
    change P.linearAction t (s : P.Space) = ((χ t : ℂ)⁻¹) • (s : P.Space)
    simpa only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val] using hPχ t (s : P.Space)
  have hv : κξ (z r) v = (χ t : ℂ) • v := hχ t v
  rw [hs, hv, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
    inv_mul_cancel₀ (Units.ne_zero (χ t)), one_smul]

private theorem tensor_splitScalar_eq_zero (hπ : HasDualInfinitesimalCharacter D C ρ P) :
    lieTensorRepresentation πS πξ Z = 0 := by
  let t : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra) :=
    ⟨UniversalEnvelopingAlgebra.ι ℂ Z, splitScalar_mem_envelopingCenter D C⟩
  obtain ⟨c, hξ, hP⟩ := hπ t
  have ht : (t : UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra) =
      UniversalEnvelopingAlgebra.ι ℂ Z := rfl
  rw [ht, UniversalEnvelopingAlgebra.lift_ι_apply] at hξ hP
  change -(πξ Z).dualMap = c • 1 at hξ
  apply TensorProduct.ext'
  intro s v
  simp only [lieTensorRepresentation_tmul, LinearMap.zero_apply]
  have hs : πS Z s = c • s := Subtype.ext (LinearMap.congr_fun hP s.val)
  have hv : πξ Z v = (-c) • v := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro ℓ
    have he : -ℓ (πξ Z v) = c • ℓ v := LinearMap.congr_fun (LinearMap.congr_fun hξ ℓ) v
    rw [map_sub, map_smul, neg_smul, ← he, neg_neg, sub_self]
  rw [hs, hv, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul,
    add_neg_cancel, zero_smul]

set_option backward.isDefEq.respectTransparency true in
/-- Opposite central characters and dual infinitesimal character identify Harris summand
cohomology with the cohomology of its restriction to the unitary pair. -/
def harrisPacketSummandUnitaryCohomologyEquiv
    (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (hPχ : HasCentralCharacter σ P.linearAction χ⁻¹)
    (hπ : HasDualInfinitesimalCharacter D C ρ P) (i : ℕ) :
    (Pₐ).tensorCohomology κS πS κξ πξ i ≃ₗ[ℂ]
      (Q).tensorCohomology ((κS).comp (ι).groupHom) ((πS).comp (ι).lieHom)
        ((κξ).comp (ι).groupHom) ((πξ).comp (ι).lieHom) i := by
  let compactTensor : Representation ℂ (D.archimedeanCentralizer C) T :=
    (κS).tprod κξ
  let lieTensor := lieTensorRepresentation πS πξ
  let unitaryCompactTensor : Representation ℂ (harrisUnitaryCompact n I d) T :=
    Representation.tprod ((κS).comp (ι).groupHom) ((κξ).comp (ι).groupHom)
  let unitaryLieTensor := lieTensorRepresentation ((πS).comp (ι).lieHom) ((πξ).comp (ι).lieHom)
  have hCompact (k : harrisUnitaryCompact n I d) :
      unitaryCompactTensor k = compactTensor ((ι).groupHom k) := rfl
  have hLie (X : HarrisUnitaryLieAlgebra n I) :
      unitaryLieTensor X = lieTensor ((ι).lieHom X) := by
    apply TensorProduct.ext'
    intro s v
    simp only [unitaryLieTensor, lieTensor, LieHom.comp_apply, lieTensorRepresentation_tmul]
  let equiv := cohomologyEquivOfTrivialSplitScalar (V := T) D C compactTensor lieTensor
    (ρ' := unitaryCompactTensor) (π' := unitaryLieTensor) hCompact hLie
    (tensor_positiveScalar_eq_one D C ρ P S hK χ hχ hPχ)
    (tensor_splitScalar_eq_zero D C ρ P S hL hπ) i
  exact equiv

end Langlands.Shimura.KottwitzReal
