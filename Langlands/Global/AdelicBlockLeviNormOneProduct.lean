import Langlands.Global.GeneralLinearStandardFamilyBlockHeights
import Langlands.Global.AdelicGLDeterminantNormOne
import Langlands.Global.AdelicNormOneQuotientIso
import Langlands.Global.AdelicSiegelMeasureReduction
import Langlands.Global.FiniteProductLeftCosetMeasure

/-! # Norm-one coordinates of a standard block Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField Topology
open scoped CategoryTheory.MonObj NNReal ENNReal

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearStandardFamily

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear AdelicGroupPoints
  GeneralLinearGroupPoints AdelicBlockEisensteinGeometry AdelicBlockDeterminantCharacter
  LeftCosetSpace
open Langlands.GeneralLinear (BlockShape)

variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)

local notation "𝕜" => CommRingCat.of F
local notation "GLG" => groupScheme (Fin n) 𝕜
local notation "J" => blockIndex F n B
local notation "M" => StandardParabolicFamily.M (family F n) (blockIndex F n B)
local notation "GLB" i => groupScheme (Fin (B.size i)) 𝕜
local notation "MB" => blockLeviScheme (Fin n) 𝕜 (blockShapeWeight B)

private local instance (d : ℕ) : IsAffine (groupScheme (Fin d) 𝕜).X.left :=
  isAffine_groupScheme (Fin d) _
private local instance (d : ℕ) : LocallyOfFiniteType (groupScheme (Fin d) 𝕜).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin d)).smooth
  inferInstance

/-- The standard scheme Levi has the product topology of its adelic matrix blocks. -/
def blockLeviAdelicEquiv :
    AdelicGroupPoints F M ≃ₜ* AdelicBlockParabolic.FullLevi F B := by
  let lP := (family F n).l J ≫ (family F n).p J
  have hlP : IsClosedSubgroup lP :=
    ((family F n).isCompatible J).levi.isClosedSubgroup.comp
      ((family F n).isCompatible J).parabolic.isClosedSubgroup
  have hClosed := isClosedEmbedding_map_of_isClosedSubgroup F lP hlP
  have heq : B.leviEmbedding (Adeles F) ∘ leviPointsHom (F := F) B =
      adelicHomeomorph F n ∘ map F M GLG lP :=
    funext (leviEmbedding_leviPointsHom (F := F) B)
  have hind : IsInducing (B.leviEmbedding (Adeles F) ∘ leviPointsHom (F := F) B) := by
    rw [heq]
    exact (adelicHomeomorph F n).toHomeomorph.isInducing.comp hClosed.isInducing
  have hlevi : IsInducing (leviPointsHom (F := F) B) :=
    IsInducing.of_comp (continuous_leviPointsHom (F := F) B)
      (continuous_subtype_val.comp (B.leviEquivContinuous (Adeles F)).continuous) hind
  have hcomp : Function.Injective (B.leviEmbedding (Adeles F) ∘ leviPointsHom (F := F) B) := by
    rw [heq]
    exact (adelicHomeomorph F n).injective.comp hClosed.injective
  let e := MulEquiv.ofBijective (leviPointsHom (F := F) B)
    ⟨Function.Injective.of_comp hcomp, surjective_leviPointsHom (F := F) B⟩
  have hcancel : (e : AdelicGroupPoints F M → _) ∘ e.symm = id :=
    funext e.apply_symm_apply
  exact
    { toMulEquiv := e
      continuous_toFun := continuous_leviPointsHom (F := F) B
      continuous_invFun := hlevi.continuous_iff.mpr (hcancel.symm ▸ continuous_id) }

/-- The norm-one condition on a standard block Levi is the norm-one determinant condition
on each block. -/
theorem mem_normOneSubgroup_iff_blockDeterminantNorm (m : AdelicGroupPoints F M) :
    m ∈ normOneSubgroup F M ↔
      ∀ i, determinantNorm F (B.size i) (blockLeviAdelicEquiv F B m i) = 1 := by
  change m ∈ normOneSubgroup F M ↔
    ∀ i, determinantNorm F (B.size i) (leviPointsHom B m i) = 1
  constructor
  · intro hm i
    rw [← matrixLeviPoint_leviIso F B m]
    exact determinantNorm_matrixLeviPoint_of_normOne F B
      (mapNormOne F M MB (leviIso F B).hom ⟨m, hm⟩).property i
  · intro hm
    exact (characterLog_eq_zero_iff F M m).mp
      (characterLog_eq_zero_of_determinantNorm F B m hm)

private abbrev blockLeviProjection (i : Fin B.length) : M ⟶ GLB i :=
  (leviIso F B).hom ≫ blockProjectionHom B 𝕜 i

omit [NumberField F] in
private theorem affinePointsEquiv_blockLeviProjection (S : CommAlgCat 𝕜)
    (m : (M).affinePoints S) (i : Fin B.length) :
    affinePointsEquiv (Fin (B.size i)) 𝕜 S ((M).affinePointsTarget
      (blockLeviProjection F B i) S m) =
    blockLeviAffineEquiv F B S ((M).affinePointsTarget (leviIso F B).hom S m) i := by
  change affinePointsEquiv (Fin (B.size i)) 𝕜 S
    (m ≫ ((leviIso F B).hom ≫ blockProjectionHom B 𝕜 i).hom.hom) = _
  rw [Grp.comp_hom_hom, ← Category.assoc]
  exact affinePointsEquiv_blockProjectionHom F B S _ i

private theorem adelicHomeomorph_blockLeviProjection (m : AdelicGroupPoints F M)
    (i : Fin B.length) :
    adelicHomeomorph F (B.size i) (map F M (GLB i) (blockLeviProjection F B i) m) =
      blockLeviAdelicEquiv F B m i := by
  change _ = leviPointsHom B m i
  rw [← matrixLeviPoint_leviIso F B m]
  exact affinePointsEquiv_blockLeviProjection F B _ m i

/-- The norm-one standard Levi is the product of the norm-one block groups, with
the product topology. -/
def blockLeviNormOneEquiv :
    normOneSubgroup F M ≃ₜ* (∀ i : Fin B.length, normOneSubgroup F (GLB i)) := by
  let e := blockLeviAdelicEquiv F B
  let matrices (x : ∀ i : Fin B.length, normOneSubgroup F (GLB i)) :
      AdelicBlockParabolic.FullLevi F B :=
    fun i => adelicHomeomorph F (B.size i) (x i).val
  have hmem (x : ∀ i : Fin B.length, normOneSubgroup F (GLB i)) :
      e.symm (matrices x) ∈ normOneSubgroup F M := by
    apply (mem_normOneSubgroup_iff_blockDeterminantNorm F B _).2
    change ∀ i, determinantNorm F (B.size i) (e (e.symm (matrices x)) i) = 1
    rw [e.apply_symm_apply]
    exact fun i => (mem_normOneSubgroup_iff_determinantNorm F (B.size i) (x i).val).1
      (x i).property
  refine
    { toFun := fun m i => mapNormOne F M (GLB i) (blockLeviProjection F B i) m
      invFun := fun x => ⟨e.symm (matrices x), hmem x⟩
      left_inv := ?_
      right_inv := ?_
      map_mul' := fun x y => funext fun i => map_mul
        (mapNormOne F M (GLB i) (blockLeviProjection F B i)) x y
      continuous_toFun := continuous_pi fun i =>
        (mapNormOne F M (GLB i) (blockLeviProjection F B i)).continuous
      continuous_invFun := ?_ }
  · intro m
    apply Subtype.ext
    apply e.injective
    rw [e.apply_symm_apply]
    funext i
    exact adelicHomeomorph_blockLeviProjection F B m.val i
  · intro x
    funext i
    apply Subtype.ext
    apply (adelicHomeomorph F (B.size i)).injective
    rw [mapNormOne_val, adelicHomeomorph_blockLeviProjection]
    change e (e.symm (matrices x)) i = matrices x i
    rw [e.apply_symm_apply]
  · have hc : Continuous matrices := continuous_pi fun i =>
      (adelicHomeomorph F (B.size i)).continuous.comp
        (continuous_subtype_val.comp (continuous_apply i))
    exact (e.symm.continuous.comp hc).subtype_mk _

@[simp]
theorem adelicHomeomorph_blockLeviNormOneEquiv (m : normOneSubgroup F M) (i : Fin B.length) :
    adelicHomeomorph F (B.size i) (blockLeviNormOneEquiv F B m i).val =
      blockLeviAdelicEquiv F B m.val i :=
  adelicHomeomorph_blockLeviProjection F B m.val i

/-- A norm-one standard Levi point is principal exactly when each block is
principal. -/
theorem blockLeviNormOneEquiv_rational (m : normOneSubgroup F M) :
    (∀ i : Fin B.length, blockLeviNormOneEquiv F B m i ∈ rationalNormOneSubgroup F (GLB i)) ↔
      m ∈ rationalNormOneSubgroup F M := by
  constructor
  · intro hm
    choose q hq using hm
    let S := CommAlgCat.of F F
    let z := (blockLeviAffineEquiv F B S).symm fun i => rationalEquiv F (B.size i) (q i)
    let r : RationalGroupPoints F M := (MB).affinePointsTarget (leviIso F B).inv S z
    have hr : (M).affinePointsTarget (leviIso F B).hom S r = z := by
      change (z ≫ (leviIso F B).inv.hom.hom) ≫ (leviIso F B).hom.hom.hom = z
      rw [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
    refine ⟨r, (blockLeviNormOneEquiv F B).injective ?_⟩
    funext i
    have hi : (M).affinePointsTarget (blockLeviProjection F B i) S r = q i := by
      apply (rationalEquiv F (B.size i)).injective
      change affinePointsEquiv (Fin (B.size i)) 𝕜 S
        ((M).affinePointsTarget (blockLeviProjection F B i) S r) = _
      rw [affinePointsEquiv_blockLeviProjection, hr]
      exact congrFun ((blockLeviAffineEquiv F B S).apply_symm_apply _) i
    change mapNormOne F M (GLB i) (blockLeviProjection F B i) (rationalNormOne F M r) =
      blockLeviNormOneEquiv F B m i
    rw [mapNormOne_rationalNormOne, hi]
    exact hq i
  · rintro ⟨q, rfl⟩ i
    exact ⟨(M).affinePointsTarget (blockLeviProjection F B i) (CommAlgCat.of F F) q,
      (mapNormOne_rationalNormOne F M (GLB i) (blockLeviProjection F B i) q).symm⟩

local notation "Γ" => (fun i : Fin B.length => rationalNormOneSubgroup F (GLB i))
local notation "Δ" => Subgroup.pi Set.univ Γ

private theorem blockLeviNormOneEquiv_mem_pi (m : normOneSubgroup F M) :
    blockLeviNormOneEquiv F B m ∈ Δ ↔ m ∈ rationalNormOneSubgroup F M := by
  simpa only [Subgroup.mem_pi, Set.mem_univ, true_implies] using
    blockLeviNormOneEquiv_rational F B m

/-- The principal norm-one quotient of a standard Levi in block coordinates. -/
def blockLeviNormOneQuotientEquiv :
    NormOneRationalQuotient F M ≃ᵐ (∀ i : Fin B.length, NormOneRationalQuotient F (GLB i)) :=
  (measurableEquivOfMulEquiv (blockLeviNormOneEquiv F B) (rationalNormOneSubgroup F M) Δ
    (blockLeviNormOneEquiv_mem_pi F B)).trans
      (piQuotientMeasurableEquiv Γ fun i => isDiscrete_rationalNormOneSubgroup F (GLB i))

@[simp]
theorem blockLeviNormOneQuotientEquiv_mk (m : normOneSubgroup F M) :
    blockLeviNormOneQuotientEquiv F B (mk (rationalNormOneSubgroup F M) m) =
      fun i => mk (Γ i) (blockLeviNormOneEquiv F B m i) := rfl

/-- In block coordinates the standard Levi norm-one quotient measure is a positive
multiple of the product of the norm-one block quotient measures. -/
def BlockLeviNormOneProductMeasureStatement : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧
    Measure.map (blockLeviNormOneQuotientEquiv F B) (normOneRationalQuotientHaarMeasure F M) =
      (c : ℝ≥0∞) • Measure.pi (fun i : Fin B.length => normOneRationalQuotientHaarMeasure F (GLB i))

theorem blockLeviNormOneProductMeasure : BlockLeviNormOneProductMeasureStatement F B := by
  let e := blockLeviNormOneEquiv F B
  let hΔ := isDiscrete_pi Γ fun i => isDiscrete_rationalNormOneSubgroup F (GLB i)
  let P := piQuotientMeasurableEquiv Γ fun i => isDiscrete_rationalNormOneSubgroup F (GLB i)
  let E := measurableEquivOfMulEquiv e (rationalNormOneSubgroup F M) Δ
    (blockLeviNormOneEquiv_mem_pi F B)
  let m₀ : Measure (normOneSubgroup F M) := Measure.haar
  let mBlock : (i : Fin B.length) → Measure (normOneSubgroup F (GLB i)) :=
    fun _ => Measure.haar
  let ν := Measure.map e m₀
  let : ν.IsHaarMeasure := e.isHaarMeasure_map m₀
  let : ν.Regular := Measure.Regular.map e.toHomeomorph
  let c := haarScalarFactor ν (Measure.pi mBlock)
  have hscalar : ν = c • Measure.pi mBlock :=
    isMulLeftInvariant_eq_smul_of_regular ν (Measure.pi mBlock)
  have htransport := measurePreserving_discreteQuotientMeasure e (rationalNormOneSubgroup F M) Δ
    (blockLeviNormOneEquiv_mem_pi F B) (isDiscrete_rationalNormOneSubgroup F M)
    hΔ m₀ ν ⟨e.continuous.measurable, rfl⟩
  have hprod := finiteProductLeftCosetMeasure Γ
    (fun i => isDiscrete_rationalNormOneSubgroup F (GLB i)) mBlock
  have hscaled :
      discreteQuotientMeasure Δ hΔ (c • Measure.pi mBlock) =
        (c : ℝ≥0∞) • discreteQuotientMeasure Δ hΔ (Measure.pi mBlock) :=
    quotientMeasure_smul Δ (Measure.pi mBlock) (fundamentalDomain Δ hΔ) (c : ℝ≥0∞)
  refine ⟨c, haarScalarFactor_pos_of_isHaarMeasure _ _, ?_⟩
  change Measure.map (P ∘ E)
    (discreteQuotientMeasure (rationalNormOneSubgroup F M) _ m₀) = _
  rw [← Measure.map_map P.measurable E.measurable]
  change Measure.map P (Measure.map
    (measurableEquivOfMulEquiv e (rationalNormOneSubgroup F M) Δ
      (blockLeviNormOneEquiv_mem_pi F B)) _) = _
  rw [htransport.map_eq, hscalar, hscaled, Measure.map_smul _ P.measurable.aemeasurable]
  exact congrArg ((c : ℝ≥0∞) • ·) hprod.map_eq

end Langlands.Global.GeneralLinearStandardFamily
