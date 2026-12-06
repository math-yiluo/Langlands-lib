import Langlands.Global.GeneralLinearResidualBlockSwapFiberIntegrals
import Langlands.Global.Factors.CuspidalPairEisensteinOpenCellFiniteTranslation
import Langlands.Representation.Shahidi.OpenCellHecke
import Langlands.Representation.Whittaker.TwoBlockLeadingTranslationProof

/-! # Finite-place coordinates of the ordinary block-swap section -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.GeneralLinearResidual

open NumberField
open CuspidalPairEisenstein
open CuspidalPairEisenstein.Oneplace
open CuspidalPairEisenstein.OpenCellExhaustion
open CuspidalPairEisenstein.FiniteTranslation (comp_openCellUnipotent_mem)
open FiniteAdelicGL (localIntegral)

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "n" => r + t + 2
local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "W" => openCellWeyl F r t
local notation "U" => openCellUnipotent F r t

/-- The parameter-twisted section evaluated on the ordinary block-swap integration cell. -/
def blockSwapTwistedKernel (φ : AdelicGL F n → ℂ) (s : ℂ) (g : AdelicGL F n) (Y : Mat) : ℂ :=
  twisted φ s (W * U Y * g)

/-- The parameter twist retains right invariance under the integral group at a spherical place. -/
theorem twisted_mul_adelicAt_of_spherical
    {φ : AdelicGL F n → ℂ} {S : Finset (FinitePlace F)}
    (hsph : IsSphericalOutside F r t S φ) (s : ℂ) (v : FinitePlace F) (hv : v ∉ S)
    {k : FiniteLocalGL F n v} (hk : k ∈ localIntegral F n v) (g : AdelicGL F n) :
    twisted φ s (g * adelicAt F n v k) = twisted φ s g := by
  rw [twisted, twisted, hsph v hv k hk g,
    heightPower_mul_compact s g _ (adelicAt_mem_standardCompact v hk)]

set_option maxHeartbeats 600000 in
/-- At an integral base point, the local fiber is the restriction to `w u'(X)` after
removing the component at the indicated place. -/
theorem exists_blockSwapLocalFiber_twistedKernel
    {φ : AdelicGL F n → ℂ} {S : Finset (FinitePlace F)}
    (hsph : IsSphericalOutside F r t S φ) (s : ℂ) (v : FinitePlace F) (hv : v ∉ S)
    (Z : Mat) (hZ : ∀ i j, matrixComponent v Z i j ∈ v.adicCompletionIntegers F)
    (g : AdelicGL F n) (hg : comp F n v g ∈ localIntegral F n v) :
    ∃ h : AdelicGL F n, comp F n v h = 1 ∧
      twisted φ s h = blockSwapTwistedKernel φ s g Z ∧
      ∀ X : Rect v, blockSwapLocalFiber v (blockSwapTwistedKernel φ s g) Z X =
        twisted φ s (h * blockAt F r t v
          (Shahidi.blockWeyl (r + 1) (t + 1) (FiniteCompletion F v) *
            Shahidi.intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v) X)) := by
  let base : AdelicGL F n := W * U Z * g
  let h := base * adelicAt F n v (comp F n v base)⁻¹
  have hh : comp F n v h = 1 := by
    rw [map_mul, comp_adelicAt, mul_inv_cancel]
  have hbase : comp F n v base ∈ localIntegral F n v := by
    change comp F n v (W * U Z * g) ∈ _
    rw [map_mul, map_mul, comp_openCellWeyl]
    exact mul_mem (mul_mem (reindex_mem_localIntegral v
      (blockWeyl_mem_integralGroup (CompletionPadic.padicField v) r t))
      (comp_openCellUnipotent_mem hZ)) hg
  refine ⟨h, hh, twisted_mul_adelicAt_of_spherical hsph s v hv (inv_mem hbase) base, ?_⟩
  intro X
  have he : W * U (localMatrix v X + Z) * g =
      h * blockAt F r t v (Shahidi.blockWeyl (r + 1) (t + 1) (FiniteCompletion F v) *
        Shahidi.intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v) X) *
        adelicAt F n v (comp F n v (U Z) * comp F n v g) := by
    rw [openCellUnipotent_add, openCellUnipotent_localMatrix]
    apply adelic_ext
    · simp [base, h, blockAt, map_mul, mul_assoc]
    · intro v'
      by_cases hv' : v' = v
      · subst v'
        simp only [map_mul, blockAt, comp_adelicAt, hh, one_mul, comp_openCellWeyl, mul_assoc]
      · simp only [map_mul, blockAt, comp_adelicAt_of_ne n hv', mul_one, one_mul, h, base]
  change twisted φ s (W * U (localMatrix v X + Z) * g) = _
  rw [he, twisted_mul_adelicAt_of_spherical hsph s v hv
    (mul_mem (comp_openCellUnipotent_mem hZ) hg)]

/-- The ordinary spherical section fiber is invariant under integral matrix translations. -/
theorem blockSwapLocalFiber_twistedKernel_add_integral
    {φ : AdelicGL F n → ℂ} {S : Finset (FinitePlace F)}
    (hsph : IsSphericalOutside F r t S φ) (s : ℂ) (v : FinitePlace F) (hv : v ∉ S)
    (Z : Mat) (hZ : ∀ i j, matrixComponent v Z i j ∈ v.adicCompletionIntegers F)
    (g : AdelicGL F n) (hg : comp F n v g ∈ localIntegral F n v)
    (X Y : Rect v) (hY : ∀ i j, Y i j ∈ v.adicCompletionIntegers F) :
    blockSwapLocalFiber v (blockSwapTwistedKernel φ s g) Z (X + Y) =
      blockSwapLocalFiber v (blockSwapTwistedKernel φ s g) Z X := by
  obtain ⟨h, _, _, hh⟩ := exists_blockSwapLocalFiber_twistedKernel hsph s v hv Z hZ g hg
  rw [hh, hh, Shahidi.intertwiningUnipotent_add, ← mul_assoc, blockAt_mul, ← mul_assoc]
  exact twisted_mul_adelicAt_of_spherical hsph s v hv (reindex_mem_localIntegral v
    (intertwiningUnipotent_mem_integralGroup (CompletionPadic.padicField v) r t Y
      (fun i j => (mem_adicCompletionIntegers_iff_canonical v _).1 (hY i j)))) _

private theorem blockSum_mem_integralGroup (v : FinitePlace F)
    {b : FiniteLocalGL F (r + 1) v} {a : FiniteLocalGL F (t + 1) v}
    (hb : b ∈ localIntegral F (r + 1) v) (ha : a ∈ localIntegral F (t + 1) v) :
    GeneralLinear.blockSum (b, a) ∈
      Shahidi.UnramifiedSection.integralGroup (CompletionPadic.padicField v) r t := by
  apply Shahidi.OpenCell.blockSum_mem_integralSubgroup
  · obtain ⟨hb₁, hb₂⟩ := (FiniteAdelicGL.mem_localIntegral F (r + 1) v b).1 hb
    exact (Conductor.mem_integralSubgroup _ _ _).2
      ⟨fun i j => (mem_adicCompletionIntegers_iff_canonical v _).1 (hb₁ i j),
        fun i j => (mem_adicCompletionIntegers_iff_canonical v _).1 (hb₂ i j)⟩
  · obtain ⟨ha₁, ha₂⟩ := (FiniteAdelicGL.mem_localIntegral F (t + 1) v a).1 ha
    exact (Conductor.mem_integralSubgroup _ _ _).2
      ⟨fun i j => (mem_adicCompletionIntegers_iff_canonical v _).1 (ha₁ i j),
        fun i j => (mem_adicCompletionIntegers_iff_canonical v _).1 (ha₂ i j)⟩

set_option maxHeartbeats 600000 in
/-- The compact target Levi acting on the rectangular variable corresponds to left
translation by the exchanged compact source Levi on the section. -/
theorem twisted_blockAt_compactLevi_mul
    {φ : AdelicGL F n → ℂ} {S : Finset (FinitePlace F)}
    (hsph : IsSphericalOutside F r t S φ) (s : ℂ) (v : FinitePlace F) (hv : v ∉ S)
    (h : AdelicGL F n) (hh : comp F n v h = 1)
    (a : localIntegral F (t + 1) v) (b : localIntegral F (r + 1) v) (X : Rect v) :
    twisted φ s (h * blockAt F r t v
      (Shahidi.blockWeyl (r + 1) (t + 1) (FiniteCompletion F v) *
        Shahidi.intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v)
          (a.val.val * X * (b.val⁻¹).val))) =
      twisted φ s ((blockShape r t).leviEmbedding (Adeles F) (localLevi F r t v b a) *
        (h * blockAt F r t v (Shahidi.blockWeyl (r + 1) (t + 1) (FiniteCompletion F v) *
          Shahidi.intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v) X))) := by
  let w := Shahidi.blockWeyl (r + 1) (t + 1) (FiniteCompletion F v)
  let u := Shahidi.intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v)
  let m := GeneralLinear.blockSum (b.val, a.val)
  let k := Shahidi.swapRank (r + 1) (t + 1) (FiniteCompletion F v)
    (GeneralLinear.blockSum (a.val, b.val))
  change twisted φ s (h * blockAt F r t v (w * u (a.val.val * X * (b.val⁻¹).val))) =
    twisted φ s ((blockShape r t).leviEmbedding (Adeles F) (localLevi F r t v b a) *
      (h * blockAt F r t v (w * u X)))
  have hk : k ∈ Shahidi.UnramifiedSection.integralGroup (CompletionPadic.padicField v) r t := by
    have hw := blockWeyl_mem_integralGroup (CompletionPadic.padicField v) r t
    have e : k = w⁻¹ * m * w := by
      dsimp only [w, m]
      rw [← Shahidi.blockWeyl_conjugate_blockSum _ _ _ a.val b.val]
      simp only [k, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]
    rw [e]
    exact mul_mem (mul_mem (inv_mem hw) (blockSum_mem_integralGroup v b.property a.property)) hw
  have he : w * u (a.val.val * X * (b.val⁻¹).val) * k = m * (w * u X) := by
    have hX : (a.val⁻¹).val * (a.val.val * X * (b.val⁻¹).val) * b.val.val = X := by
      calc
        _ = ((a.val⁻¹).val * a.val.val) * X * ((b.val⁻¹).val * b.val.val) := by
          simp only [Matrix.mul_assoc]
        _ = X := by
          rw [show (a.val⁻¹).val * a.val.val = 1 from congrArg Units.val (inv_mul_cancel a.val),
            show (b.val⁻¹).val * b.val.val = 1 from congrArg Units.val (inv_mul_cancel b.val),
            Matrix.one_mul, Matrix.mul_one]
    dsimp only [w, u, k, m]
    rw [Whittaker.blockWeyl_intertwiningUnipotent_mul_exchanged_blockSum, hX]
  have hc : Commute h (blockAt F r t v m) := commute_adelicAt v hh _
  rw [← blockAt_blockSum, ← mul_assoc (blockAt F r t v m), ← hc.eq, mul_assoc h,
    ← blockAt_mul, ← he, blockAt_mul v (w * u (a.val.val * X * (b.val⁻¹).val)) k,
    ← mul_assoc h]
  exact (twisted_mul_adelicAt_of_spherical hsph s v hv (reindex_mem_localIntegral v hk) _).symm

end Langlands.Global.GeneralLinearResidual
