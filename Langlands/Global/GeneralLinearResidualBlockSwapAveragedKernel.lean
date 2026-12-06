import Langlands.Global.GeneralLinearResidualBlockSwapLeviAverage
import Langlands.Global.GeneralLinearResidualBlockSwapSliceGeometry
import Langlands.Global.GeneralLinearResidualBlockSwapSphericalPresentations
import Langlands.Global.RankinSelberg.ContragredientDualSplit
import Langlands.Representation.Shahidi.BlockSwapSphericalLevi

/-! # The common compact average of the ordinary and spherical block-swap kernels -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory NumberField

namespace Langlands.Global.GeneralLinearResidual

open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation cuspidalContragredientExistence)
open CuspidalPairEisenstein CuspidalPairEisenstein.Oneplace
open CuspidalPairEisenstein.OpenCellExhaustion (matrixComponent)
open FiniteAdelicGL (localIntegral)
open GeneralLinear (blockSum)
open GeneralLinear.PositiveSpherical (isUniformizingElement_of_ord_eq_one)
open Shahidi Unramified
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality sphericalSection value
  sphericalSection_mul_integral sphericalSection_value sphericalValue normalizedCharacter_apply
  halfModulusCharacter_apply)
open CuspidalPairFunctionalEquation (residueCardinality)
open CuspidalPairEulerConvergence (two_le_residueCardinality)
open RankinSelbergGlobal.ContragredientDualSplit (ofTuple_map_inv)

universe u uQ

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}
  (v : FinitePlace F)

local notation "rank" => r + t + 2
local notation "E" => CompletionPadic.padicField v
local notation "L" => FiniteCompletion F v
local notation "Rect" => Matrix (Fin (t + 1)) (Fin (r + 1)) L
local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "Kint" m:max => localIntegral F m v
local notation "KP" => Kint (t + 1) × Kint (r + 1)
local notation "ν" => Measure.prod (localIntegralProbabilityHaar v (t + 1))
  (localIntegralProbabilityHaar v (r + 1))
local notation "W" => blockWeyl (r + 1) (t + 1) L
local notation "U" => intertwiningUnipotent (r + 1) (t + 1) L
local notation "G" m:max => FiniteLocalGL F m v
local notation "B" => UnramifiedSection.shape r t
local notation "I" => UnramifiedSection.integralGroup E r t
local notation "embed" => GeneralLinear.BlockShape.leviEmbedding (blockShape r t) (Adeles F)

private local instance : ValuativeRel L := (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField L := (CompletionPadic.topologicalData v).localField
private local instance (m : ℕ) : MeasurableSpace (Kint m) := borel _

private theorem hq : IsResidueCardinality (F := L) (residueCardinality v) := rfl

private theorem hqCanonical :
    @IsResidueCardinality L _ (E).canonicalTopologicalData.valuativeRel
      (E).canonicalTopologicalData.topology (E).canonicalTopologicalData.localField
      (residueCardinality v) := rfl

private theorem mem_spherical {j : ℕ} (a : Kint (j + 1)) :
    a.val ∈ Correspondence.sphericalSubgroup E j :=
  (SetLike.ext_iff.mp (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup F v j) a.val).mp a.property

private theorem upper_mem_radical (Y : Matrix (Fin (r + 1)) (Fin (t + 1)) L) :
    upper (r + 1) (t + 1) L Y ∈ (B).unipotentSubgroup L := by
  rw [GeneralLinear.BlockShape.mem_unipotentSubgroup_iff, twoBlocks_mem_parabolic_iff]
  refine ⟨upper_second_first (r + 1) (t + 1) L Y, ?_⟩
  intro i
  fin_cases i
  · intro a b
    exact (congrArg₂ (upper (r + 1) (t + 1) L Y).val (twoBlocks_index_first (Nat.succ_pos r)
      (Nat.succ_pos t) a) (twoBlocks_index_first (Nat.succ_pos r) (Nat.succ_pos t) b)).trans
      (upper_first_first (r + 1) (t + 1) L Y a b)
  · intro a b
    exact (congrArg₂ (upper (r + 1) (t + 1) L Y).val (twoBlocks_index_second (Nat.succ_pos r)
      (Nat.succ_pos t) a) (twoBlocks_index_second (Nat.succ_pos r) (Nat.succ_pos t) b)).trans
      (upper_second_second (r + 1) (t + 1) L Y a b)

set_option maxHeartbeats 900000 in
private theorem localBorel_kernel_compact_cell {π : Lˣ} (hπ : FML.ord L (π : L) = 1)
    (α : Fin (r + 1) → ℂˣ) (β : Fin (t + 1) → ℂˣ) (s : ℂ) (X : Rect)
    (Y : Matrix (Fin (r + 1)) (Fin (t + 1)) L) (g₁ : G (r + 1)) (g₂ : G (t + 1))
    (k : G ((r + 1) + (t + 1))) (hk : k ∈ I)
    (hx : W * U X = upper (r + 1) (t + 1) L Y * blockSum (g₁, g₂) * k) (a : KP) :
    localBlockSwapSphericalSection v hπ α β s (a.1.val.val * X * (a.2.val⁻¹).val) =
      sphericalBorelLeviValue E (isUniformizingElement_of_ord_eq_one hπ) α (fun j => (β j)⁻¹) s
        (a.2.val * g₁) (a.1.val * g₂) := by
  let hϖ := isUniformizingElement_of_ord_eq_one hπ
  let b₁ := a.2.val
  let b₂ := a.1.val
  let M := blockSum (b₁, b₂)
  let C := swapRank (r + 1) (t + 1) L (blockSum (b₂, b₁))
  let XX := b₂.val * X * (b₁⁻¹).val
  let YY := b₁.val * Y * (b₂⁻¹).val
  let z := blockSwapShiftedTuple (two_le_residueCardinality v) α β s
  let f := value hϖ (r + 1 + t) (sphericalSection hϖ (r + 1 + t) (hq v) z)
  have hM : M ∈ I := OpenCell.blockSum_mem_integralSubgroup
    (v := ValuativeRel.valuation L) (mem_spherical v a.2) (mem_spherical v a.1)
  have hW : W ∈ I := blockWeyl_mem_integralGroup E r t
  have hC : C ∈ I := by
    have he : C = W⁻¹ * M * W := by
      dsimp only [M]
      rw [← blockWeyl_conjugate_blockSum _ _ _ b₂ b₁]
      group
      rfl
    rw [he]
    exact mul_mem (mul_mem (inv_mem hW) hM) hW
  have he : W * U XX * C = M * (W * U X) := by
    have e : (b₂⁻¹).val * XX * b₁.val = X := by
      change (b₂⁻¹).val * (b₂.val * X * (b₁⁻¹).val) * b₁.val = X
      calc
        _ = ((b₂⁻¹).val * b₂.val) * X * ((b₁⁻¹).val * b₁.val) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel, inv_mul_cancel,
          Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
    dsimp only [C, M]
    rw [Whittaker.blockWeyl_intertwiningUnipotent_mul_exchanged_blockSum, e]
  have he' : M * (W * U X) = upper (r + 1) (t + 1) L YY *
      blockSum (b₁ * g₁, b₂ * g₂) * k := by
    have hmove : M * upper (r + 1) (t + 1) L Y =
        upper (r + 1) (t + 1) L YY * M := OpenCell.blockSum_mul_upper (K := E) b₁ b₂ Y
    rw [hx, ← mul_assoc M, ← mul_assoc M, hmove, mul_assoc (upper (r + 1) (t + 1) L YY)]
    exact congrArg (fun d => upper (r + 1) (t + 1) L YY * d * k)
      ((blockSum (R := L)).map_mul (b₁, b₂) (g₁, g₂)).symm
  let detNorm := (E).canonicalTopologicalData.determinantNorm ((r + 1) + (t + 1))
  have hD₀ : detNorm (W * U XX) = 1 :=
    OpenCell.determinantNorm_blockWeyl_mul_intertwiningUnipotent (K := E) (r := r) (t := t) hϖ XX
  have hD₁ : detNorm (W * U XX * C) = detNorm (W * U XX) :=
    UnramifiedSection.determinantNorm_mul_integral (K := E) (n := r + 1 + t) (W * U XX) C hC
  have hD : detNorm
      (upper (r + 1) (t + 1) L YY * blockSum (b₁ * g₁, b₂ * g₂) * k) = 1 :=
    (congrArg (fun x => detNorm x) (he.trans he').symm).trans (hD₁.trans hD₀)
  change f (W * U XX) = _
  calc
    _ = f (W * U XX * C) := (sphericalSection_mul_integral hϖ (r + 1 + t) _ z _ hC).symm
    _ = f (upper (r + 1) (t + 1) L YY * blockSum (b₁ * g₁, b₂ * g₂) * k) :=
      congrArg f (he.trans he')
    _ = _ := by
      have h := shiftedSphericalSection_eq_leviValue E hϖ α (fun j => (β j)⁻¹) s
        (upper_mem_radical v YY) hk _ _ hD
      simpa only [f, z, blockSwapShiftedTuple, Fin.append, residueCardinality,
        sphericalSection_value, sphericalValue, normalizedCharacter_apply,
        halfModulusCharacter_apply] using h

set_option maxHeartbeats 800000 in
private theorem localBorel_kernel_average {π : Lˣ} (hπ : FML.ord L (π : L) = 1)
    (α : Fin (r + 1) → ℂˣ) (β : Fin (t + 1) → ℂˣ) (s : ℂ) (X : Rect)
    (Y : Matrix (Fin (r + 1)) (Fin (t + 1)) L) (g₁ : G (r + 1)) (g₂ : G (t + 1))
    (k : G ((r + 1) + (t + 1))) (hk : k ∈ I)
    (hx : W * U X = upper (r + 1) (t + 1) L Y * blockSum (g₁, g₂) * k) :
    localBlockSwapCompactAverage v (localBlockSwapSphericalSection v hπ α β s) X =
      levFactor s (localLevi F r t v g₁ g₂) *
        averagedBorelSphericalSection E (isUniformizingElement_of_ord_eq_one hπ) (hqCanonical v) α g₁ *
        averagedBorelSphericalSection E (isUniformizingElement_of_ord_eq_one hπ) (hqCanonical v)
          (fun j => (β j)⁻¹) g₂ := by
  let hϖ := isUniformizingElement_of_ord_eq_one hπ
  let f₁ (x : G (r + 1)) :=
    let : TopologicalSpace L := (E).canonicalTopologicalData.topology
    let : IsNonarchimedeanLocalField L := (E).canonicalTopologicalData.localField
    value hϖ r (sphericalSection hϖ r (hqCanonical v) α) (x * g₁)
  let f₂ (x : G (t + 1)) :=
    let : TopologicalSpace L := (E).canonicalTopologicalData.topology
    let : IsNonarchimedeanLocalField L := (E).canonicalTopologicalData.localField
    value hϖ t (sphericalSection hϖ t (hqCanonical v) (fun j => (β j)⁻¹)) (x * g₂)
  let A := levFactor s (localLevi F r t v g₁ g₂)
  let C₁ := averagedBorelSphericalSection E hϖ (hqCanonical v) α g₁
  let C₂ := averagedBorelSphericalSection E hϖ (hqCanonical v) (fun j => (β j)⁻¹) g₂
  have hp (a : KP) : localBlockSwapSphericalSection v hπ α β s
        (a.1.val.val * X * (a.2.val⁻¹).val) = A * (f₂ a.1.val * f₁ a.2.val) := by
    rw [localBorel_kernel_compact_cell v hπ α β s X Y g₁ g₂ k hk hx, sphericalBorelLeviValue,
      OpenCell.twoBlockModulus_mul_first
        (determinantNorm_eq_one_of_mem_spherical E (mem_spherical v a.2))]
    rw [OpenCell.twoBlockModulus_mul_second _
      (determinantNorm_eq_one_of_mem_spherical E (mem_spherical v a.1))]
    change ((twoBlockModulus E g₁ g₂ : ℝ) : ℂ) ^ _ * f₁ a.2.val * f₂ a.1.val = _
    rw [← levFactor_localLevi]
    change A * f₁ a.2.val * f₂ a.1.val = _
    ring
  have h₁ : ∫ b : Kint (r + 1), f₁ b.val ∂localIntegralProbabilityHaar v (r + 1) = C₁ :=
    integral_localIntegralProbabilityHaar v f₁
  have h₂ : ∫ a : Kint (t + 1), f₂ a.val ∂localIntegralProbabilityHaar v (t + 1) = C₂ :=
    integral_localIntegralProbabilityHaar v f₂
  calc
    _ = ∫ a : KP, A * (f₂ a.1.val * f₁ a.2.val) ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall hp)
    _ = A * ∫ a : KP, f₂ a.1.val * f₁ a.2.val ∂ν := integral_const_mul _ _
    _ = A * (C₂ * C₁) := congrArg (A * ·)
      ((integral_prod_mul (fun a : Kint (t + 1) => f₂ a.val) (fun b : Kint (r + 1) => f₁ b.val)).trans
        (congrArg₂ (· * ·) h₂ h₁))
    _ = A * C₁ * C₂ := by ring

variable [CompactSpace (AdeleQuotient F)]

/-- The compact Levi average of the finite-place fiber of the ordinary twisted integral. -/
def averagedBlockSwapSectionFiber (φ : AdelicGL F rank → ℂ) (s : ℂ)
    (g : AdelicGL F rank) (Z : Mat) : Rect → ℂ :=
  localBlockSwapCompactAverage v (blockSwapLocalFiber v (blockSwapTwistedKernel φ s g) Z)

set_option maxHeartbeats 1200000 in
/-- The compact Levi average of the ordinary local fiber is the same average of the
spherical Borel kernel multiplied by the value at the integral base point. -/
theorem localBlockSwapCompactAverage_fiber_eq
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {φ : AdelicGL F rank → ℂ} {S : Finset (FinitePlace F)}
    (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ) (hv : v ∉ S)
    (D : CuspidalSpectralPresentation.{u, uQ} T) (D' : CuspidalSpectralPresentation.{u, uQ} T')
    (Dd : CuspidalSpectralPresentation.{u, uQ} (dualRealization T'))
    (hvD : v ∉ D.exceptional) (hvD' : v ∉ D'.exceptional) (hvDd : v ∉ Dd.exceptional)
    (d : BlockSwapSphericalParameters D D' v hvD hvD') (s : ℂ)
    (Z : Mat) (hZ : ∀ i j, matrixComponent v Z i j ∈ v.adicCompletionIntegers F)
    (g : AdelicGL F rank) (hg : comp F rank v g ∈ Kint rank) (X : Rect) :
    averagedBlockSwapSectionFiber v φ s g Z X =
      localBlockSwapCompactAverage v (d.kernel s) X * blockSwapTwistedKernel φ s g Z := by
  obtain ⟨h, hh, hbase, hf⟩ := exists_blockSwapLocalFiber_twistedKernel hsph.1 s v hv Z hZ g hg
  obtain ⟨M, k, hk, hM, ht⟩ := exists_twistedLeviSlice_at_integral v hφ s h (by rw [hh]; exact one_mem _)
  let hϖ := isUniformizingElement_of_ord_eq_one d.ord_uniformizer
  obtain ⟨Y, g₁, g₂, k₀, hk₀, hx⟩ := OpenCell.exists_eq_upper_mul_blockSum_mul hϖ (W * U X)
  have hp (a : KP) : blockSwapLocalFiber v (blockSwapTwistedKernel φ s g) Z
      (a.1.val.val * X * (a.2.val⁻¹).val) =
        twisted φ s (embed (M * localLevi F r t v (a.2.val * g₁) (a.1.val * g₂)) * k) := by
    rw [hf, twisted_blockAt_compactLevi_mul hsph.1 s v hv h hh a.1 a.2, hx]
    exact (twisted_blockAt_cell_eq_levi v hφ hsph.1 s hv h hh (upper_mem_radical v Y) hk₀
      a.2.val g₁ a.1.val g₂).trans (ht _ _)
  have hbulk : averagedBlockSwapSectionFiber v φ s g Z X =
      compactLeviSectionAverage v φ s M k g₁ g₂ :=
    integral_congr_ae (Filter.Eventually.of_forall hp)
  have hβ : Eigenvalues.ofTuple (fun j => (d.rightDualTuple j)⁻¹) = Dd.spectralSystem.eigenvalues v hvDd := by
    have hd := CuspidalOperatorRealization.eigenvalues_eq_map_inv_of_isContragredientOf
      T' (dualRealization T') D' Dd (cuspidalContragredientExistence F t T').choose_spec v hvD' hvDd
    rw [hd, ← d.rightDualSpectrum, ofTuple_map_inv]
    rfl
  rw [hbulk, compactLeviSectionAverage_eq v hsph hv D Dd hvD hvDd hϖ (hq v)
    d.leftTuple _ d.leftSpectrum hβ s M hk g₁ g₂, ← hM, hbase]
  exact congrArg (· * blockSwapTwistedKernel φ s g Z)
    (localBorel_kernel_average v d.ord_uniformizer d.leftTuple d.rightDualTuple s X Y g₁ g₂ k₀ hk₀ hx).symm

end Langlands.Global.GeneralLinearResidual
