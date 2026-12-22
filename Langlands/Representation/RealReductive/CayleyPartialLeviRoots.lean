import Langlands.Representation.RealReductive.CayleyPartialLeviTriple

/-! # Root restriction along a partial split component -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive TensorProduct
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (Q : ParabolicPair R)
  {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsThetaStableCartan h)
  (hle : Q.splitPart ≤ (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
set_option maxHeartbeats 2500000
local notation "M₀" => Q.zeroLevi.identityComponent
local notation "T" => Q.partialLeviCartan h
local notation "j" => Q.connectedZeroLeviInclusion
local notation "ι" => Q.partialLeviCartanInclusion h

/-- Projection along the chosen split part onto the intersection with the
Lie algebra of the connected zero Levi. -/
def partialLeviProjection : h →ₗ[ℝ] T where
  toFun Y := by
    let B : R.lieAlgebra := ⟨_, Q.splitPart_le (Q.splitProj_mem ((Y : R.lieAlgebra) : A))⟩
    have hB : (B : A) ∈ Q.splitPart := Q.splitProj_mem _
    have hm : ((Y : R.lieAlgebra) : A) - (B : A) ∈ (M₀).lieAlgebra := by
      rw [Q.zeroLevi.identityComponent_lieAlgebra]
      exact Q.mem_zeroLevi_lieAlgebra.mpr
        (Q.sub_splitProj_mem_zeroLeviLieAlgebra (Q.cartan_mem_leviLie hh hle Y.property))
    exact ⟨⟨_,hm⟩,h.sub_mem Y.property (Q.splitPart_mem_cartan_of_le hle hB)⟩
  map_add' X Y := by
    apply Subtype.ext
    apply Subtype.ext
    let x := ((X : R.lieAlgebra) : A)
    let y := ((Y : R.lieAlgebra) : A)
    change x + y - Q.splitProj (x + y) = (x - Q.splitProj x) + (y - Q.splitProj y)
    rw [map_add]
    abel
  map_smul' t X := by
    apply Subtype.ext
    apply Subtype.ext
    let x := ((X : R.lieAlgebra) : A)
    change t • x - Q.splitProj (t • x) = t • (x - Q.splitProj x)
    rw [map_smul, smul_sub]

local notation "p" => Q.partialLeviProjection hh hle

@[simp] theorem partialLeviProjection_inclusion (Y : T) : p (ι Y) = Y := by
  apply Subtype.ext
  apply Subtype.ext
  let y := ((Y : (M₀).lieAlgebra) : A)
  change y - Q.splitProj y = y
  rw [show Q.splitProj y = 0 from (Q.mem_connectedZeroLevi_iff.mp (Y : (M₀).lieAlgebra).property).2,
    sub_zero]

theorem partialLeviProjection_split (Y : h) (hY : ((Y : R.lieAlgebra) : A) ∈ Q.splitPart) : p Y = 0 :=
  Subtype.ext (Subtype.ext (sub_eq_zero.mpr (Q.splitProj_of_mem hY).symm))

@[simp] theorem restriction_partialLeviExtension (β : T →ₗ[ℝ] ℂ) : (β.comp p).comp ι = β := by
  ext Y
  simp only [LinearMap.comp_apply, partialLeviProjection_inclusion]

variable {α : h →ₗ[ℝ] ℂ}
  (hz : ∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ Q.splitPart → α Z = 0)

include hz in
theorem partialLeviExtension_restriction : (α.comp ι).comp p = α := by
  ext Y
  have hs : (((Y - ι (p Y) : h) : R.lieAlgebra) : A) ∈ Q.splitPart := by
    let y := ((Y : R.lieAlgebra) : A)
    change y - (y - Q.splitProj y) ∈ Q.splitPart
    rw [sub_sub_cancel]
    exact Q.splitProj_mem _
  have he := hz _ hs
  rw [map_sub, sub_eq_zero] at he
  exact he.symm

/-- Complexified inclusion of the connected zero Levi. -/
def partialLeviComplexInclusion : (M₀).complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra :=
  LinearMap.baseChange ℂ (j).toLinearMap
local notation "J" => Q.partialLeviComplexInclusion

private theorem partialLeviComplexInclusion_tmul (a : ℂ) (X : (M₀).lieAlgebra) :
    J (a ⊗ₜ[ℝ] X) = a ⊗ₜ[ℝ] j X := rfl

private theorem partialLeviComplexInclusion_injective : Function.Injective J := by
  have hi : Function.Injective j := LieSubalgebra.inclusion_injective _
  have he := Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) (j).toLinearMap hi
  rwa [partialLeviComplexInclusion, LinearMap.baseChange_eq_lTensor]

private theorem partialLeviComplexInclusion_bracket (Z : (M₀).lieAlgebra) (W : (M₀).complexLieAlgebra) :
    J ⁅(1 : ℂ) ⊗ₜ[ℝ] Z,W⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] j Z,J W⁆ := by
  induction W using TensorProduct.inductionOn with
  | tmul a X => simp only [LieAlgebra.ExtendScalars.bracket_tmul, partialLeviComplexInclusion_tmul,
      LieHom.map_lie]
  | add X Y hx hy => rw [LieRing.lie_add, map_add, hx, hy, map_add, LieRing.lie_add]

private theorem partialLeviComplexInclusion_split (Z : R.lieAlgebra) (hz : (Z : A) ∈ Q.splitPart)
    (W : (M₀).complexLieAlgebra) : ⁅(1 : ℂ) ⊗ₜ[ℝ] Z,J W⁆ = 0 := by
  induction W using TensorProduct.inductionOn with
  | tmul a X =>
    have hc := (Q.mem_leviLie.mp (Q.mem_connectedZeroLevi_iff.mp X.property).1).2 _ hz
    have hb : ⁅Z, j X⁆ = 0 := Subtype.ext (sub_eq_zero.mpr hc.eq.symm)
    rw [partialLeviComplexInclusion_tmul, LieAlgebra.ExtendScalars.bracket_tmul, hb,
      TensorProduct.tmul_zero]
  | add X Y hx hy => rw [map_add, LieRing.lie_add, hx, hy, add_zero]

include hh hle hz in
theorem partialLeviComplexInclusion_mem_iff (W : (M₀).complexLieAlgebra) :
    J W ∈ R.cartanRootSpace h α ↔ W ∈ (M₀).cartanRootSpace T (α.comp ι) := by
  rw [RealReductiveGroup.mem_cartanRootSpace, RealReductiveGroup.mem_cartanRootSpace]
  constructor
  · intro hw Y
    apply Q.partialLeviComplexInclusion_injective
    rw [partialLeviComplexInclusion_bracket, map_smul]
    exact hw (ι Y)
  · intro hw Y
    obtain ⟨Z,B,hB,hY⟩ := Q.exists_partialLeviCartan_add_split hh hle Y
    let B' : h := ⟨B,Q.splitPart_mem_cartan_of_le hle hB⟩
    have he : ι Z + B' = Y := Subtype.ext hY
    have hb := congrArg J (hw Z)
    rw [partialLeviComplexInclusion_bracket, map_smul] at hb
    rw [← he, map_add α, hz B' hB, add_zero]
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (j Z + B),J W⁆ = _
    rwa [TensorProduct.tmul_add, LieRing.add_lie, Q.partialLeviComplexInclusion_split B hB, add_zero]

include hh hle hz in
private theorem exists_partialLeviComplexInclusion_eq (ha : α ≠ 0)
    {V : R.complexLieAlgebra} (hv : V ∈ R.cartanRootSpace h α) : ∃ W, J W = V := by
  obtain ⟨X,Y,hxy⟩ := R.exists_eq_one_tmul_add_I_tmul V
  have parts (H : A) (hH : H ∈ Q.splitPart) :
      ((X : A) * H = H * X ∧ traceForm (X : A) H = 0) ∧
      ((Y : A) * H = H * Y ∧ traceForm (Y : A) H = 0) := by
    let B : R.lieAlgebra := ⟨H,Q.splitPart_le hH⟩
    have hB : B ∈ h := Q.splitPart_mem_cartan_of_le hle hH
    let Z : h := ⟨B,hB⟩
    have hb := (R.mem_cartanRootSpace h).mp hv Z
    rw [hz Z hH, zero_smul, hxy, LieRing.lie_add, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul] at hb
    have hx : ⁅B,X⁆ = 0 := by simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hb
    have hy : ⁅B,Y⁆ = 0 := by simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hb
    have hb0 : (1 : ℂ) ⊗ₜ[ℝ] B ∈ R.cartanRootSpace h 0 := by
      apply (R.mem_cartanRootSpace h).mpr
      intro D
      have hd : ⁅(D : R.lieAlgebra),B⁆ = 0 :=
        Subtype.ext (sub_eq_zero.mpr (R.commute_of_mem_cartan hh.1 D.property hB).eq)
      simp [LieAlgebra.ExtendScalars.bracket_tmul, hd]
    have ht : R.complexTraceForm V ((1 : ℂ) ⊗ₜ[ℝ] B) = 0 := by
      by_contra hn
      exact ha (by simpa using add_eq_zero_of_complexTraceForm_ne_zero hv hb0 hn)
    rw [hxy, map_add, LinearMap.add_apply, R.complexTraceForm_tmul, R.complexTraceForm_tmul,
      mul_one, mul_one] at ht
    refine ⟨⟨(sub_eq_zero.mp (congrArg (fun W : R.lieAlgebra => (W : A)) hx)).symm,?_⟩,
      ⟨(sub_eq_zero.mp (congrArg (fun W : R.lieAlgebra => (W : A)) hy)).symm,?_⟩⟩
    · change regularTrace A ((X : A) * (B : A)) = 0
      simpa [Complex.real_smul, lieAlgebraTraceForm_apply] using congrArg Complex.re ht
    · change regularTrace A ((Y : A) * (B : A)) = 0
      simpa [Complex.real_smul, lieAlgebraTraceForm_apply] using congrArg Complex.im ht
  have hx : (X : A) ∈ (M₀).lieAlgebra := by
    rw [Q.zeroLevi.identityComponent_lieAlgebra]
    exact Q.mem_zeroLevi_lieAlgebra.mpr ⟨X.property, fun H hH => (parts H hH).1⟩
  have hy : (Y : A) ∈ (M₀).lieAlgebra := by
    rw [Q.zeroLevi.identityComponent_lieAlgebra]
    exact Q.mem_zeroLevi_lieAlgebra.mpr ⟨Y.property, fun H hH => (parts H hH).2⟩
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨_,hx⟩ : (M₀).lieAlgebra) + Complex.I ⊗ₜ[ℝ] (⟨_,hy⟩ : (M₀).lieAlgebra),?_⟩
  rw [map_add, partialLeviComplexInclusion_tmul, partialLeviComplexInclusion_tmul]
  exact hxy.symm

include hh hle hz in
/-- Restriction detects roots among forms vanishing on the chosen split part. -/
theorem isCartanRoot_partialLevi_iff : (M₀).IsCartanRoot T (α.comp ι) ↔ R.IsCartanRoot h α := by
  constructor
  · rintro ⟨hne,hroot⟩
    refine ⟨fun ha => hne (by rw [ha, LinearMap.zero_comp]), ?_⟩
    obtain ⟨W,hw,hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hroot
    exact (Submodule.ne_bot_iff _).mpr ⟨J W, (Q.partialLeviComplexInclusion_mem_iff hh hle hz W).mpr hw,
      fun he => hw0 (Q.partialLeviComplexInclusion_injective (he.trans (map_zero J).symm))⟩
  · rintro ⟨hne,hroot⟩
    refine ⟨fun ha => hne ?_, ?_⟩
    · rw [← Q.partialLeviExtension_restriction hh hle hz, ha, LinearMap.zero_comp]
    obtain ⟨V,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hroot
    obtain ⟨W,rfl⟩ := Q.exists_partialLeviComplexInclusion_eq hh hle hz hne hv
    exact (Submodule.ne_bot_iff _).mpr ⟨W, (Q.partialLeviComplexInclusion_mem_iff hh hle hz W).mp hv,
      fun he => hv0 (by rw [he, map_zero])⟩

/-- Extending a Levi root by zero on the split part gives an ambient root. -/
theorem isCartanRoot_partialLeviExtension {β : T →ₗ[ℝ] ℂ} (hb : (M₀).IsCartanRoot T β) :
    R.IsCartanRoot h (β.comp p) := by
  have hz' : ∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ Q.splitPart → (β.comp p) Z = 0 := by
    intro Z hZ
    rw [LinearMap.comp_apply, Q.partialLeviProjection_split hh hle Z hZ, map_zero]
  exact (Q.isCartanRoot_partialLevi_iff hh hle hz').mp (by rwa [restriction_partialLeviExtension])

include hh hle hz in
/-- Strong orthogonality descends when both forms vanish on the split part. -/
theorem stronglyOrthogonal_partialLevi {β : h →ₗ[ℝ] ℂ}
    (hb : ∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ Q.splitPart → β Z = 0)
    (ho : R.AreStronglyOrthogonalCartanRoots h α β) :
    (M₀).AreStronglyOrthogonalCartanRoots T (α.comp ι) (β.comp ι) := by
  have hp : ∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ Q.splitPart → (α + β) Z = 0 := by
    intro Z hZ
    rw [LinearMap.add_apply,hz Z hZ,hb Z hZ,add_zero]
  have hm : ∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ Q.splitPart → (α - β) Z = 0 := by
    intro Z hZ
    rw [LinearMap.sub_apply,hz Z hZ,hb Z hZ,sub_zero]
  refine ⟨fun he => ho.1 ?_,fun he => ho.2.1 ?_,
    fun he => ho.2.2.1 ((Q.isCartanRoot_partialLevi_iff hh hle hp).mp he),
    fun he => ho.2.2.2 ((Q.isCartanRoot_partialLevi_iff hh hle hm).mp he)⟩
  · change (α + β).comp ι = 0 at he
    rw [← Q.partialLeviExtension_restriction hh hle hp, he, LinearMap.zero_comp]
  · change (α - β).comp ι = 0 at he
    rw [← Q.partialLeviExtension_restriction hh hle hm, he, LinearMap.zero_comp]

/-- The negative coroot roots downstairs are exactly the restrictions of
negative coroot roots vanishing on the split part. -/
theorem ncard_negativeCorootRoots_partialLevi (C : R.RealCartanRootTriple h α)
    (ha : ∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ Q.splitPart → (α Z).re = 0) :
    (C.partialLeviTriple hh Q hle ha).negativeCorootRoots.ncard =
      {γ ∈ C.negativeCorootRoots | ∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ Q.splitPart → γ Z = 0}.ncard := by
  let D := C.partialLeviTriple hh Q hle ha
  have he (γ : T →ₗ[ℝ] ℂ) : (γ.comp p) C.coroot = γ D.coroot := by
    change γ (p (ι D.coroot)) = _
    rw [partialLeviProjection_inclusion]
  apply Set.BijOn.ncard_eq (f := fun γ : T →ₗ[ℝ] ℂ => γ.comp p)
  refine ⟨fun γ hg => ⟨⟨Q.isCartanRoot_partialLeviExtension hh hle hg.1,?_⟩,?_⟩,?_,?_⟩
  · rw [he]
    exact hg.2
  · intro Z hZ
    rw [LinearMap.comp_apply, Q.partialLeviProjection_split hh hle Z hZ, map_zero]
  · exact (show Function.LeftInverse (fun γ : h →ₗ[ℝ] ℂ => γ.comp ι)
      (fun γ : T →ₗ[ℝ] ℂ => γ.comp p) from Q.restriction_partialLeviExtension hh hle).injective.injOn
  · rintro γ ⟨⟨hr,hs⟩,hγ⟩
    refine ⟨γ.comp ι,⟨(Q.isCartanRoot_partialLevi_iff hh hle hγ).mpr hr,?_⟩,
      Q.partialLeviExtension_restriction hh hle hγ⟩
    exact hs

end Langlands.RealReductive.ParabolicPair
