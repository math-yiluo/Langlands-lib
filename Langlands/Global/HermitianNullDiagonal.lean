import Langlands.Global.HermitianNullChart

/-! # The rational subgroup in adelic null-vector coordinates -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000
open Langlands.Shimura Module Set

namespace Langlands.Global.WeilSiegel


open MeasureTheory MeasureTheory.Measure
open scoped TensorProduct ENNReal

variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "a₁" => (1 : ℝ) ⊗ₜ[ℚ] (a:B)
local notation "a₂" => (1 : Af) ⊗ₜ[ℚ] (a:B)
local notation "S" => σ.baseChange ℝ
local notation "W" => σ.baseChange Af
local notation "L" => adelicFrameLineGroup σ a
local notation "N" => adelicFrameNullGroup σ a
local notation "P" => (A × Bf)
local notation "J" => adelicFrameSkew σ
local notation "L₀" => frameLineGroup σ (a:B)
local notation "N₀" => frameNullGroup σ (a:B)
local notation "H" => adelicFrameUnitary σ a

section Extension
variable (R : Type) [CommRing R] [Algebra ℚ R]
local notation "D" => R ⊗[ℚ] B
local notation "τ" => σ.baseChange R
local notation "b" => (1 : R) ⊗ₜ[ℚ] (a:B)
local notation "j" => (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] D)

/-- Extension of a line isometry to a rational coefficient algebra. -/
def extendFrameLine : L₀ →* frameLineGroup τ b where
  toFun l := ⟨Units.map (j).toMonoidHom l.val,by
    change τ (1 ⊗ₜ[ℚ] l.val.val) * b * (1 ⊗ₜ[ℚ] l.val.val) = b
    rw [AlgebraInvolution.baseChange_tmul,Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,one_mul,one_mul,
      show σ l.val.val * (a:B) * l.val.val = (a:B) from l.property]⟩
  map_one' := Subtype.ext (map_one (Units.map (j).toMonoidHom))
  map_mul' l m := Subtype.ext (map_mul (Units.map (j).toMonoidHom) l.val m.val)

/-- Extension of the central additive coordinate. -/
def extendFrameSkew : frameSkew σ →+ frameSkew τ where
  toFun x := ⟨1 ⊗ₜ[ℚ] x.val,by
    change τ (1 ⊗ₜ[ℚ] x.val) = -(1 ⊗ₜ[ℚ] x.val)
    rw [AlgebraInvolution.baseChange_tmul,show σ x.val = -x.val from x.property,
      TensorProduct.tmul_neg]⟩
  map_zero' := Subtype.ext (TensorProduct.tmul_zero _ _)
  map_add' x y := Subtype.ext (TensorProduct.tmul_add _ _ _)

variable [Module.Finite ℚ B]
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : MeasurableSpace Bf := borel _
private local instance : MeasurableSpace Aˣ := borel _
private local instance : MeasurableSpace Bfˣ := borel _

/-- Extend isometries fixing the middle vector. -/
def extendFrameNull : N₀ →* frameNullGroup τ b :=
  ((extendFrameUnitary σ a R).comp (N₀).subtype).codRestrict _ fun g => by
    have h := extendFrameUnitary_extension σ a R g.val (0,1,0)
    rw [show g.val.val (0,1,0) = (0,1,0) from g.property] at h
    rw [show frameExtension R (0,1,(0:B)) = (0,1,0) by simp [frameExtension]; rfl] at h
    exact h

private theorem extendFrameNull_coordinates (ha : IsUnit (a:B)) (g : N₀)
    (hr : IsUnit b) (hs : τ b = b) (hc : algebraMap ℚ R (2:ℚ)⁻¹ + algebraMap ℚ R (2:ℚ)⁻¹ = 1)
    (hs₀ : σ a = a) (hc₀ : (2:ℚ)⁻¹ + (2:ℚ)⁻¹ = 1) :
    frameNullCoordinates τ b hr hs _ hc (extendFrameNull σ a R g) =
      (extendFrameLine σ a R (frameNullLine σ a ha g), j (frameNullShift σ a g),
        extendFrameSkew σ R (frameNullSkew σ a ha hs₀ _ hc₀ g)) := by
  let G := extendFrameNull σ a R g
  have hu := extendFrameUnitary_extension σ a R g.val (1,0,0)
  have hp := extendFrameUnitary_extension σ a R g.val (0,0,1)
  rw [show frameExtension R (1,0,(0:B)) = (1,0,0) by simp [frameExtension]; rfl] at hu
  rw [show frameExtension R (0,0,(1:B)) = (0,0,1) by simp [frameExtension]; rfl] at hp
  have e₁ : frameNullShift τ b G = 1 ⊗ₜ[ℚ] frameNullShift σ a g := congrArg Prod.fst hp
  have e₂ : frameNullMiddle τ b G = 1 ⊗ₜ[ℚ] frameNullMiddle σ a g :=
    congrArg (fun z => z.2.1) hp
  refine Prod.ext (Subtype.ext (Units.ext ?_)) (Prod.ext e₁ (Subtype.ext ?_))
  · change (frameNullLine τ b hr G).val.val = 1 ⊗ₜ[ℚ] (frameNullLine σ a ha g).val.val
    rw [frameNullLine_val,frameNullLine_val]
    exact congrArg Prod.fst hu
  · change frameNullMiddle τ b G + algebraMap ℚ R (2:ℚ)⁻¹ •
      (τ (frameNullShift τ b G) * b * frameNullShift τ b G) =
      1 ⊗ₜ[ℚ] (frameNullMiddle σ a g + (2:ℚ)⁻¹ •
        (σ (frameNullShift σ a g) * (a:B) * frameNullShift σ a g))
    rw [e₁,e₂,AlgebraInvolution.baseChange_tmul,Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,one_mul,one_mul,TensorProduct.tmul_add,
      TensorProduct.tmul_smul,IsScalarTower.algebraMap_smul]

end Extension

/-- Rational line isometries diagonally embedded in the two line factors. -/
def frameLineDiagonal : L₀ →* L := (extendFrameLine σ a ℝ).prod (extendFrameLine σ a Af)

/-- Rational additive translations at both places. -/
def frameShiftDiagonal : B →+ P :=
  (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A).toAddMonoidHom.prod
    (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf).toAddMonoidHom

/-- Rational central translations at both places. -/
def frameSkewDiagonal : frameSkew σ →+ J :=
  (extendFrameSkew σ ℝ).prod (extendFrameSkew σ Af)

/-- Inclusion of the two null-vector stabilizers into the two ambient groups. -/
def frameNullInclusion : N →* H :=
  (frameNullGroup S a₁).subtype.prodMap (frameNullGroup W a₂).subtype

theorem frameNullInclusion_injective : Function.Injective (frameNullInclusion σ a) :=
  fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

variable [Module.Finite ℚ B]
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : MeasurableSpace Bf := borel _
private local instance : MeasurableSpace Aˣ := borel _
private local instance : MeasurableSpace Bfˣ := borel _

/-- Rational elements in the product of the two null-vector stabilizers. -/
def frameNullDiagonal : N₀ →* N := (extendFrameNull σ a ℝ).prod (extendFrameNull σ a Af)

local notation "Γ" => Subgroup.comap (frameNullInclusion σ a) (MonoidHom.range (frameUnitaryDiagonal σ a))

theorem frameNullDiagonal_range : (frameNullDiagonal σ a).range = Γ := by
  ext g
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u.val,rfl⟩
  · rintro ⟨u,hu⟩
    have h : u.val (0,1,0) = (0,1,0) := by
      apply frameDiagonal_injective
      have he : frameDiagonal (B := B) (0,1,0) = ((0,1,0),(0,1,0)) := by
        simp [frameDiagonal,frameExtension]; exact ⟨rfl,rfl⟩
      have hf (z : B × B × B) : frameDiagonal (u.val z) =
          (((frameUnitaryDiagonal σ a u).1.val (frameDiagonal z).1),
            (frameUnitaryDiagonal σ a u).2.val (frameDiagonal z).2) :=
        Prod.ext (extendFrameUnitary_extension σ a ℝ u z).symm
          (extendFrameUnitary_extension σ a Af u z).symm
      rw [hf,he,hu]
      exact Prod.ext g.1.property g.2.property
    exact ⟨⟨u,h⟩,frameNullInclusion_injective σ a hu⟩

variable (ha : IsUnit (a:B))
local notation "e" => adelicFrameNullChart σ a ha

/-- The rational subgroup of the stabilizer is cut out independently in
the line, shift and skew coordinates of the adelic chart. -/
theorem mem_rationalFrameNull_iff (g : N) :
    g ∈ Γ ↔ (e g).1 ∈ (frameLineDiagonal σ a).range ∧
      (e g).2.1 ∈ (frameShiftDiagonal (B := B)).range ∧
      (e g).2.2 ∈ (frameSkewDiagonal σ).range := by
  have hs : σ a = a := sub_eq_zero.mp a.property
  have hc : (2:ℚ)⁻¹ + (2:ℚ)⁻¹ = 1 := by norm_num
  let e₀ := frameNullCoordinates σ (a:B) ha hs _ hc
  have hd (u : N₀) : e (frameNullDiagonal σ a u) =
      (frameLineDiagonal σ a (e₀ u).1, frameShiftDiagonal (e₀ u).2.1,
        frameSkewDiagonal σ (e₀ u).2.2) := by
    have h₁ := extendFrameNull_coordinates σ a ℝ ha u
      (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A))
      (realLevel_symmetric σ a) (by rw [← map_add,hc,map_one]) hs hc
    have h₂ := extendFrameNull_coordinates σ a Af ha u
      (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf))
      (by rw [AlgebraInvolution.baseChange_tmul,hs]) (by rw [← map_add,hc,map_one]) hs hc
    exact congrArg₂
      (fun z w => ((z.1,w.1),(z.2.1,w.2.1),(z.2.2,w.2.2))) h₁ h₂
  rw [← frameNullDiagonal_range]
  constructor
  · rintro ⟨u,rfl⟩
    rw [hd]
    exact ⟨⟨(e₀ u).1,rfl⟩,⟨(e₀ u).2.1,rfl⟩,⟨(e₀ u).2.2,rfl⟩⟩
  · rintro ⟨⟨l,hl⟩,⟨p,hp⟩,⟨s,hs'⟩⟩
    refine ⟨e₀.symm (l,p,s),(e).injective ?_⟩
    rw [hd,e₀.apply_symm_apply]
    exact Prod.ext hl (Prod.ext hp hs')

end Langlands.Global.WeilSiegel
