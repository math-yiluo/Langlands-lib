import Langlands.Shimura.PEL.HarrisNonEllipticWittConjugacy
import Langlands.Shimura.PEL.HarrisNormOneParabolicHaar

/-! # The norm-one centralizer in Witt Levi coordinates -/

noncomputable section

open NumberField Topology
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

variable {r : ℕ} {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "P" => harrisRealIsotropicLineStabilizer D C (Nat.succ_pos r)
local notation "P₀" => harrisNormOneParabolic D C
local notation "L₀" => harrisNormOneWittLevi D C
local notation "M" => harrisRealNormalizedLevi D C
local notation "AP" => Multiplicative ℝ

/-- Inclusion of the real split and compact Levi factors into the norm-one group. -/
def harrisNormOneWittLeviInclusion : AP × M →* G₁ :=
  (harrisNormOneParabolicInclusion D C).comp
    ((L₀).subtype.comp (harrisNormOneWittLeviProduct D C).toMonoidHom)

local notation "j" => harrisNormOneWittLeviInclusion D C

theorem isEmbedding_harrisNormOneWittLeviInclusion : IsEmbedding j :=
  (isClosedEmbedding_harrisNormOneParabolicInclusion D C).isEmbedding.comp
    (IsEmbedding.subtypeVal.comp (harrisNormOneWittLeviProduct D C).toHomeomorph.isEmbedding)

theorem harrisNormOneWittLeviInclusion_val (x : AP × M) :
    (j x).val =
      ((harrisRealLeviSplit D C x.1 : P) : G) * (x.2.val : G) := by
  change (((harrisNormOneWittLeviProduct D C x).val.val : P) : G) = _
  rw [harrisNormOneWittLeviProduct_val, Subgroup.coe_mul]

/-- The centralizer of the real point restricted to the compact Levi factor. -/
abbrev harrisNormOneCompactLeviCentralizer (δ : G) : Subgroup M :=
  (sliceCentralizer D δ).comap ((j).comp (MonoidHom.inr AP M))

theorem isClosed_harrisNormOneCompactLeviCentralizer (δ : G) :
    IsClosed (harrisNormOneCompactLeviCentralizer D C δ : Set M) :=
  (isClosed_sliceCentralizer D δ).preimage
    ((isEmbedding_harrisNormOneWittLeviInclusion D C).continuous.comp
      (continuous_const.prodMk continuous_id))

variable {γ : AlgebraInvolution.Points D.rationalInvolution ℝ}
  (R : HarrisWittLeviRepresentative D C γ)

local notation "δ" => (R.conjugator.val⁻¹ * γ * R.conjugator.val)
local notation "H" => sliceCentralizer D δ
local notation "HM" => harrisNormOneCompactLeviCentralizer D C δ

theorem harrisNormOneWittLeviInclusion_mem_sliceCentralizer_split (t : AP) :
    j (t, 1) ∈ H := by
  have hr : harrisRealLeviRetraction D C R.point = R.point := R.point_mem
  have ht := harrisRealLeviSplit_commute D C t R.point
  rw [hr] at ht
  have hcomm : Commute (j (t, 1)).val (normalized σ δ).val := by
    rw [harrisNormOneWittLeviInclusion_val, ← R.point_eq]
    change Commute (((harrisRealLeviSplit D C t : P) : G) * 1) (R.point : G)
    rw [mul_one]
    exact congrArg (fun p : P => (p : G)) ht.eq
  change (j (t, 1))⁻¹ * normalized σ δ * j (t, 1) = normalized σ δ
  apply Subtype.ext
  change (j (t, 1)).val⁻¹ * (normalized σ δ).val * (j (t, 1)).val = (normalized σ δ).val
  rw [mul_assoc, hcomm.symm.eq, inv_mul_cancel_left]

private theorem mem_sliceCentralizer_pair (x : AP × M) :
    j x ∈ H ↔ x.2 ∈ HM := by
  have hmul : j x = j (x.1, 1) * j (1, x.2) := by
    rw [← map_mul]
    simp
  rw [hmul]
  exact (H).mul_mem_cancel_left
    (harrisNormOneWittLeviInclusion_mem_sliceCentralizer_split D C R x.1)

/-- The slice centralizer of the conjugate is the direct product of the split
factor and the centralizer in the compact Levi factor. -/
def harrisNormOneWittLeviCentralizerEquiv : (AP × HM) ≃ₜ* H := by
  let f : AP × HM →* H :=
    ((j).comp ((MonoidHom.id AP).prodMap (HM).subtype)).codRestrict H
      fun x => (mem_sliceCentralizer_pair D C R (x.1, x.2.val)).mpr x.2.property
  have hf : IsEmbedding f := by
    apply (IsEmbedding.subtypeVal.of_comp_iff).mp
    exact (isEmbedding_harrisNormOneWittLeviInclusion D C).comp
      (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨p, hp, hpL⟩ := R.centralizer_lifts x
    have hp₀ : p ∈ P₀ := by
      change scale σ (p : G) = 1
      rw [hp, scale_normOne σ x.val]
    let p₀ : L₀ := ⟨⟨p, hp₀⟩, hpL⟩
    obtain ⟨q, hq⟩ := (harrisNormOneWittLeviProduct D C).surjective p₀
    have hval : j q = x.val := by
      apply Subtype.ext
      change (((harrisNormOneWittLeviProduct D C q).val.val : P) : G) = x.val.val
      rw [hq]
      exact hp
    have hm : q.2 ∈ HM := (mem_sliceCentralizer_pair D C R q).mp (by rw [hval]; exact x.property)
    exact ⟨(q.1, ⟨q.2, hm⟩), Subtype.ext hval⟩
  exact
    { toMulEquiv := MulEquiv.ofBijective f ⟨hf.injective, hs⟩
      continuous_toFun := hf.continuous
      continuous_invFun := (hf.toHomeomorphOfSurjective hs).symm.continuous }

@[simp]
theorem harrisNormOneWittLeviCentralizerEquiv_val (x : AP × HM) :
    (harrisNormOneWittLeviCentralizerEquiv D C R x).val = j (x.1, x.2.val) := rfl

end Langlands.Shimura.KottwitzReal
