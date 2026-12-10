import Langlands.Representation.RealReductive.Bridge.HarrisNormOneRegularityStatement
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentRegular
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant
import Langlands.Shimura.PEL.HarrisRegularEllipticSliceCentralizer

/-! # The discriminant and ellipticity of Harris norm-one points -/

noncomputable section

open NumberField
open Langlands.HarmonicAnalysis.UnitConjugation
open Langlands.Shimura Langlands.Shimura.KottwitzReal
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "H" => ↥(normOne σ)
local notation "R" => harrisSimilitude D C
local notation "S" => harrisNormOneRealReductive D C
local notation "Z" => (R).zeroGroup

private theorem not_isCompact_harris_sliceCentralizer [Module.Finite ℚ A]
    {g : G} (hg : IsSemisimple D C g) (he : ¬ IsElliptic D C g) :
    ¬ IsCompact (sliceCentralizer D g : Set H) := by
  obtain ⟨B⟩ := nonempty_nonEllipticFrame D C hg he
  let U := B.basis C.distinguished
  let i := B.leftIndex
  let read (x : H) : ℝ := ((U⁻¹.val * pointMatrices D C x.val C.distinguished * U.val) i i).re
  have hp : Continuous (fun x : H => pointMatrices D C x.val C.distinguished) :=
    (continuous_apply C.distinguished).comp
      ((continuous_pointMatrices D C).comp continuous_subtype_val)
  have hread : Continuous read :=
    Complex.continuous_re.comp
      (((continuous_const.mul hp).mul continuous_const).matrix_elem i i)
  intro hc
  obtain ⟨b, hb⟩ := hc.bddAbove_image hread.continuousOn
  let r := Units.mk0 (max b 0 + 1) (by linarith [le_max_right b (0 : ℝ)] : max b 0 + 1 ≠ 0)
  have hsplit : B.splitPoint r ∈ sliceCentralizer D g := by
    simpa only [NonEllipticFrame.deformed, NonEllipticFrame.rotation_zero,
      Subgroup.coe_one, mul_one] using B.splitPoint_mem_sliceCentralizer_deformed r 0
  have hx := hb (Set.mem_image_of_mem read hsplit)
  have hval : read (B.splitPoint r) = (r : ℝ) := by
    change ((U⁻¹.val * pointMatrices D C (B.splitPoint r).val C.distinguished * U.val) i i).re = _
    rw [B.pointMatrices_splitPoint]
    change ((U⁻¹.val * (U.val * Matrix.diagonal (B.splitEigenvalue r C.distinguished) *
      U⁻¹.val) * U.val) i i).re = _
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one,
      Matrix.diagonal_apply_eq, B.splitEigenvalue_distinguished, i, splitDiagonal_left,
      Complex.ofReal_re]
  rw [hval] at hx
  change max b 0 + 1 ≤ b at hx
  linarith [le_max_left b (0 : ℝ)]

private theorem harrisNormOne_isRegular [Module.Finite ℚ A] [ConnectedSpace Z]
    {g : Z} (hg : IsRegularSemisimple D C (g : G)) : (S).IsRegular g := by
  apply ((R).isRegular_zeroReductive_iff (isInnerType_harrisSimilitude D C) g).2
  have hpre : IsPreconnected (Set.range (fun z : Z => (z : G))) :=
    isPreconnected_range continuous_subtype_val
  have hcc : (g : G) ∈ connectedComponent (1 : G) :=
    hpre.subset_connectedComponent ⟨1, rfl⟩ ⟨g, rfl⟩
  apply isRegular_of_rootMultiplicity_le (R) hcc
  intro y hy
  let x₀ : Subgroup.connectedComponentOfOne G := ⟨g, hcc⟩
  let y₀ : Subgroup.connectedComponentOfOne G := ⟨y, hy⟩
  rw [← charpoly_identityComponent_adjoint (R) x₀, ← charpoly_identityComponent_adjoint (R) y₀,
    rootMultiplicity_identityComponent_adjoint, rootMultiplicity_identityComponent_adjoint]
  apply Nat.add_le_add_left
  have hrank := natTrailingDegree_adjoint_normalized D C hg
  let e : H ≃ₜ* Z := normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)
  have he : (normalized σ (g : G)).val = (g : G) :=
    congrArg (fun x : H => x.val) (normalized_normOne D (e.symm g))
  have hpoint : normOneMatrixRealization D C (normalized σ (g : G)) = pointMatrices D C g := by
    change pointMatrices D C (normalized σ (g : G)).val = _
    rw [he]
  rw [hpoint] at hrank
  change (adjointEndomorphism ℂ (pointMatrices D C (g : G))).charpoly.natTrailingDegree ≤ _
  rw [hrank]
  exact lieAlgebraRank_le ℂ _

/-- Regularity passes from the Harris placewise condition and ellipticity is
the compactness condition on the corresponding norm-one centralizer. -/
theorem harrisNormOneRegularity : HarrisNormOneRegularityStatement D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro hconn g hg
  let : ConnectedSpace Z := hconn
  have hreg := harrisNormOne_isRegular D C hg
  refine ⟨hreg, ?_⟩
  let e : H ≃ₜ* Z := normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)
  have himage : e '' (sliceCentralizer D (g : G) : Set H) =
      ((Subgroup.centralizer ({g} : Set Z) ⊓ (S).zeroGroup : Subgroup Z) : Set Z) := by
    rw [show (S).zeroGroup = ⊤ from (R).zeroGroup_zeroReductive (isInnerType_harrisSimilitude D C),
      inf_top_eq]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change e x ∈ Subgroup.centralizer ({g} : Set Z)
      rw [Subgroup.mem_centralizer_singleton_iff]
      apply Subtype.ext
      exact (mem_sliceCentralizer_iff_commute D).mp hx |>.eq
    · intro hz
      change z ∈ Subgroup.centralizer ({g} : Set Z) at hz
      rw [Subgroup.mem_centralizer_singleton_iff] at hz
      refine ⟨e.symm z, (mem_sliceCentralizer_iff_commute D).mpr ?_, e.apply_symm_apply z⟩
      exact congrArg Subtype.val hz
  have hcompact : IsCompact (e '' (sliceCentralizer D (g : G) : Set H)) ↔
      IsCompact (sliceCentralizer D (g : G) : Set H) :=
    e.toHomeomorph.isCompact_image
  unfold RealReductiveGroup.IsEllipticRegular
  rw [← himage, hcompact]
  exact ⟨fun h => by
    by_contra he
    exact not_isCompact_harris_sliceCentralizer D C (hg.isSemisimple D C) he h.2,
    fun he => ⟨hreg, isCompact_sliceCentralizer_of_isRegularElliptic D C hg he⟩⟩

end Langlands.RealReductive.Bridge
