import Langlands.AlgebraicGeometry.Picard.FieldCubeTrivialityProof
import Langlands.AlgebraicGeometry.Picard.LineBundleIsoClassGroup

/-! # Removing the two parameter faces of a line bundle on a field cube -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.AlgebraicGeometry.Picard.FieldCubeParameter

open LineBundle

local notation "PClass" => IsoClasses pullbackTensorComparisonIsIso
local notation "pullClass" => pullbackHom pullbackTensorComparisonIsIso

section Coordinates

variable {S : Scheme.{u}} (X Y Z : Over S)

private abbrev P := X ⨯ (Y ⨯ Z)

/-- Replace the first coordinate by its specified base point. -/
def replaceFirst (x₀ : Over.mk (𝟙 S) ⟶ X) : P X Y Z ⟶ P X Y Z :=
  prod.snd ≫ CubeFace.first X Y Z x₀

/-- Replace the second coordinate by its specified base point. -/
def replaceSecond (y₀ : Over.mk (𝟙 S) ⟶ Y) : P X Y Z ⟶ P X Y Z :=
  prod.lift prod.fst (prod.snd ≫ prod.snd) ≫ CubeFace.second X Y Z y₀

/-- Replace the third coordinate by its specified base point. -/
def replaceThird (z₀ : Over.mk (𝟙 S) ⟶ Z) : P X Y Z ⟶ P X Y Z :=
  prod.lift prod.fst (prod.snd ≫ prod.fst) ≫ CubeFace.third X Y Z z₀

variable (x₀ : Over.mk (𝟙 S) ⟶ X) (y₀ : Over.mk (𝟙 S) ⟶ Y) (z₀ : Over.mk (𝟙 S) ⟶ Z)

private lemma first_replace :
    CubeFace.first X Y Z x₀ ≫ replaceFirst X Y Z x₀ = CubeFace.first X Y Z x₀ := by
  simp [replaceFirst, CubeFace.first, ← Category.assoc]

private lemma second_replace :
    CubeFace.second X Y Z y₀ ≫ replaceSecond X Y Z y₀ = CubeFace.second X Y Z y₀ := by
  unfold replaceSecond
  have h : CubeFace.second X Y Z y₀ ≫ prod.lift prod.fst (prod.snd ≫ prod.snd) = 𝟙 _ := by
    apply prod.hom_ext <;> simp [CubeFace.second]
  rw [← Category.assoc, h, Category.id_comp]

private lemma third_replace :
    CubeFace.third X Y Z z₀ ≫ replaceThird X Y Z z₀ = CubeFace.third X Y Z z₀ := by
  unfold replaceThird
  have h : CubeFace.third X Y Z z₀ ≫ prod.lift prod.fst (prod.snd ≫ prod.fst) = 𝟙 _ := by
    apply prod.hom_ext <;> simp [CubeFace.third]
  rw [← Category.assoc, h, Category.id_comp]

private lemma replaceSecond_first :
    replaceSecond X Y Z y₀ ≫ replaceFirst X Y Z x₀ =
      replaceFirst X Y Z x₀ ≫ replaceSecond X Y Z y₀ := by
  apply prod.hom_ext
  · simp [replaceFirst, replaceSecond, CubeFace.first, CubeFace.second]
  · apply prod.hom_ext <;>
      simp [replaceFirst, replaceSecond, CubeFace.first, CubeFace.second]

private lemma replaceThird_first :
    replaceThird X Y Z z₀ ≫ replaceFirst X Y Z x₀ =
      replaceFirst X Y Z x₀ ≫ replaceThird X Y Z z₀ := by
  apply prod.hom_ext
  · simp [replaceFirst, replaceThird, CubeFace.first, CubeFace.third]
  · apply prod.hom_ext <;>
      simp [replaceFirst, replaceThird, CubeFace.first, CubeFace.third]

private lemma replaceThird_second :
    replaceThird X Y Z z₀ ≫ replaceSecond X Y Z y₀ =
      replaceSecond X Y Z y₀ ≫ replaceThird X Y Z z₀ := by
  apply prod.hom_ext
  · simp [replaceSecond, replaceThird, CubeFace.second, CubeFace.third]
  · apply prod.hom_ext <;>
      simp [replaceSecond, replaceThird, CubeFace.second, CubeFace.third]

/-- The inclusion of the third factor over two specified parameter points. -/
def parameterFibre (x : Over.mk (𝟙 S) ⟶ X) (y : Over.mk (𝟙 S) ⟶ Y) :
    Z ⟶ P X Y Z :=
  prod.lift (Over.mkIdTerminal.from Z ≫ x)
    (prod.lift (Over.mkIdTerminal.from Z ≫ y) (𝟙 Z))

private lemma parameterFibre_replaceFirst
    (x : Over.mk (𝟙 S) ⟶ X) (y : Over.mk (𝟙 S) ⟶ Y) :
    parameterFibre X Y Z x y ≫ replaceFirst X Y Z x₀ = parameterFibre X Y Z x₀ y := by
  apply prod.hom_ext
  · simp [parameterFibre, replaceFirst, CubeFace.first]
  · simp [parameterFibre, replaceFirst, CubeFace.first]

private lemma parameterFibre_replaceSecond
    (x : Over.mk (𝟙 S) ⟶ X) (y : Over.mk (𝟙 S) ⟶ Y) :
    parameterFibre X Y Z x y ≫ replaceSecond X Y Z y₀ = parameterFibre X Y Z x y₀ := by
  apply prod.hom_ext
  · simp [parameterFibre, replaceSecond, CubeFace.second]
  · apply prod.hom_ext <;> simp [parameterFibre, replaceSecond, CubeFace.second]

private lemma parameterFibre_replaceThird
    (x : Over.mk (𝟙 S) ⟶ X) (y : Over.mk (𝟙 S) ⟶ Y) :
    parameterFibre X Y Z x y ≫ replaceThird X Y Z z₀ =
      Over.mkIdTerminal.from Z ≫ prod.lift x (prod.lift y z₀) := by
  apply prod.hom_ext
  · simp [parameterFibre, replaceThird, CubeFace.third]
  · apply prod.hom_ext <;> simp [parameterFibre, replaceThird, CubeFace.third]

end Coordinates

/-- Divide a line-bundle class by its pullback under the coordinate replacement. -/
def removeFace {X : Scheme.{u}} (e : X ⟶ X) (c : PClass X) : PClass X :=
  c / pullClass e c

private lemma removeFace_on_face {X Y : Scheme.{u}} {e : X ⟶ X} {i : Y ⟶ X}
    (hi : i ≫ e = i) (c : PClass X) : pullClass i (removeFace e c) = 1 := by
  rw [removeFace, map_div, pullbackHom_comp, hi]
  exact div_self' _

private lemma div_div_swap {A : Type*} [CommGroup A] (a b c d : A) :
    a / b / (c / d) = a / c / (b / d) := by
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

private lemma removeFace_comm {X : Scheme.{u}} {e d : X ⟶ X}
    (h : e ≫ d = d ≫ e) (c : PClass X) :
    removeFace e (removeFace d c) = removeFace d (removeFace e c) := by
  simp only [removeFace, map_div, pullbackHom_comp]
  rw [h]
  exact div_div_swap _ _ _ _

private theorem carrier_trivial_of_pullback_class {A B : Scheme.{u}} (f : A ⟶ B)
    (L : LineBundle B) (h : pullClass f (isoClass pullbackTensorComparisonIsIso L) = 1) :
    Nonempty ((Scheme.Modules.pullback f).obj L.obj ≅ structureSheaf A) := by
  have hc : isoClass pullbackTensorComparisonIsIso ((LineBundle.pullback f).obj L) =
      isoClass pullbackTensorComparisonIsIso (trivial A) := h
  obtain ⟨e⟩ := isoClass_eq_iff.mp hc
  exact ⟨(LineBundle.forget A).mapIso e⟩

private theorem eq_one_of_faces (k : Type u) [Field k]
    (X Y Z : Over (Spec (CommRingCat.of k)))
    (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (y₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)
    (z₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    [Smooth Y.hom] [IsProper Y.hom] [GeometricallyConnected Y.hom]
    [Smooth Z.hom] [GeometricallyConnected Z.hom]
    (c : PClass (P X Y Z).left)
    (h₁ : pullClass (CubeFace.first X Y Z x₀).left c = 1)
    (h₂ : pullClass (CubeFace.second X Y Z y₀).left c = 1)
    (h₃ : pullClass (CubeFace.third X Y Z z₀).left c = 1) :
    c = 1 := by
  revert h₁ h₂ h₃
  refine IsoClasses.ind ?_ c
  intro L h₁ h₂ h₃
  have hleft := carrier_trivial_of_pullback_class (CubeFace.first X Y Z x₀).left L h₁
  have hmid := carrier_trivial_of_pullback_class (CubeFace.second X Y Z y₀).left L h₂
  have hright := carrier_trivial_of_pullback_class (CubeFace.third X Y Z z₀).left L h₃
  obtain ⟨e⟩ := fieldCubeTrivialitySmoothThird k X Y Z
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance x₀ y₀ z₀ L hleft hmid hright
  have e' : L ≅ trivial (P X Y Z).left := ObjectProperty.isoMk _ e
  exact isoClass_eq_of_iso e'

/-- Removing the first two section faces leaves a line-bundle class pulled back
from the two parameter factors. -/
theorem twoAxisNormalizedClass_eq_replaceThird (k : Type u) [Field k]
    (X Y Z : Over (Spec (CommRingCat.of k)))
    (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (y₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)
    (z₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    [Smooth Y.hom] [IsProper Y.hom] [GeometricallyConnected Y.hom]
    [Smooth Z.hom] [GeometricallyConnected Z.hom]
    (c : PClass (P X Y Z).left) :
    let c' := removeFace (replaceSecond X Y Z y₀).left (removeFace (replaceFirst X Y Z x₀).left c)
    c' = pullClass (replaceThird X Y Z z₀).left c' := by
  let e₁ := (replaceFirst X Y Z x₀).left
  let e₂ := (replaceSecond X Y Z y₀).left
  let e₃ := (replaceThird X Y Z z₀).left
  let c' := removeFace e₂ (removeFace e₁ c)
  have h₁ : (CubeFace.first X Y Z x₀).left ≫ e₁ = (CubeFace.first X Y Z x₀).left :=
    congrArg Over.Hom.left (first_replace X Y Z x₀)
  have h₂ : (CubeFace.second X Y Z y₀).left ≫ e₂ = (CubeFace.second X Y Z y₀).left :=
    congrArg Over.Hom.left (second_replace X Y Z y₀)
  have h₃ : (CubeFace.third X Y Z z₀).left ≫ e₃ = (CubeFace.third X Y Z z₀).left :=
    congrArg Over.Hom.left (third_replace X Y Z z₀)
  have h₂₁ : e₂ ≫ e₁ = e₁ ≫ e₂ := congrArg Over.Hom.left (replaceSecond_first X Y Z x₀ y₀)
  have h₃₁ : e₃ ≫ e₁ = e₁ ≫ e₃ := congrArg Over.Hom.left (replaceThird_first X Y Z x₀ z₀)
  have h₃₂ : e₃ ≫ e₂ = e₂ ≫ e₃ := congrArg Over.Hom.left (replaceThird_second X Y Z y₀ z₀)
  have hleft : pullClass (CubeFace.first X Y Z x₀).left (removeFace e₃ c') = 1 := by
    dsimp only [c']
    rw [removeFace_comm h₂₁, removeFace_comm h₃₁]
    exact removeFace_on_face h₁ _
  have hmid : pullClass (CubeFace.second X Y Z y₀).left (removeFace e₃ c') = 1 := by
    dsimp only [c']
    rw [removeFace_comm h₃₂]
    exact removeFace_on_face h₂ _
  have hright := removeFace_on_face h₃ c'
  have hc : c' / pullClass e₃ c' = 1 :=
    eq_one_of_faces k X Y Z x₀ y₀ z₀ (removeFace e₃ c') hleft hmid hright
  exact div_eq_one.mp hc

/-- The normalized comparison of four rational parameter fibres is trivial. -/
theorem parameterFibreClass_div_eq (k : Type u) [Field k]
    (X Y Z : Over (Spec (CommRingCat.of k)))
    (x₀ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (y₀ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)
    (z₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    [Smooth Y.hom] [IsProper Y.hom] [GeometricallyConnected Y.hom]
    [Smooth Z.hom] [GeometricallyConnected Z.hom]
    (c : PClass (P X Y Z).left) :
    pullClass (parameterFibre X Y Z x y).left c / pullClass (parameterFibre X Y Z x₀ y).left c =
      pullClass (parameterFibre X Y Z x y₀).left c / pullClass (parameterFibre X Y Z x₀ y₀).left c := by
  let w := (parameterFibre X Y Z x y).left
  let e₁ := (replaceFirst X Y Z x₀).left
  let e₂ := (replaceSecond X Y Z y₀).left
  let e₃ := (replaceThird X Y Z z₀).left
  let c' := removeFace e₂ (removeFace e₁ c)
  have hn : c' = pullClass e₃ c' := twoAxisNormalizedClass_eq_replaceThird k X Y Z x₀ y₀ z₀ c
  have hw : w ≫ e₃ = (Over.mkIdTerminal.from Z).left ≫ (prod.lift x (prod.lift y z₀)).left :=
    congrArg Over.Hom.left (parameterFibre_replaceThird X Y Z z₀ x y)
  have : Unique (Spec (CommRingCat.of k)) :=
    ⟨⟨IsLocalRing.closedPoint k⟩, fun z ↦ Subsingleton.elim (α := PrimeSpectrum k) z _⟩
  have ht : pullClass w c' = 1 := calc
    pullClass w c' = pullClass (w ≫ e₃) c' :=
      (congrArg (pullClass w) hn).trans (pullbackHom_comp pullbackTensorComparisonIsIso w e₃ c')
    _ = 1 := pullbackHom_eq_one_of_factor (Y := Spec (CommRingCat.of k))
      pullbackTensorComparisonIsIso _ _ hw.symm c'
  have h₁ : w ≫ e₁ = (parameterFibre X Y Z x₀ y).left :=
    congrArg Over.Hom.left (parameterFibre_replaceFirst X Y Z x₀ x y)
  have h₂ : w ≫ e₂ = (parameterFibre X Y Z x y₀).left :=
    congrArg Over.Hom.left (parameterFibre_replaceSecond X Y Z y₀ x y)
  have h₂₁ : (parameterFibre X Y Z x y₀).left ≫ e₁ = (parameterFibre X Y Z x₀ y₀).left :=
    congrArg Over.Hom.left (parameterFibre_replaceFirst X Y Z x₀ x y₀)
  simp only [c', removeFace, map_div, pullbackHom_comp, ← Category.assoc, h₁, h₂, h₂₁] at ht
  exact div_eq_one.mp ht

/-- Removing the first two faces of a line-bundle class leaves a class from the
two parameter factors of a smooth field cube with proper parameters. -/
def FieldCubeParameterPullbackStatement : Prop :=
  ∀ (k : Type u) [Field k] (X Y Z : Over (Spec (CommRingCat.of k)))
    (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (y₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)
    (z₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    [Smooth Y.hom] [IsProper Y.hom] [GeometricallyConnected Y.hom]
    [Smooth Z.hom] [GeometricallyConnected Z.hom]
    (c : PClass (X ⨯ (Y ⨯ Z)).left),
    let c' := removeFace (replaceSecond X Y Z y₀).left (removeFace (replaceFirst X Y Z x₀).left c)
    c' = pullClass (replaceThird X Y Z z₀).left c'

theorem fieldCubeParameterPullback : FieldCubeParameterPullbackStatement.{u} := by
  intro k _ X Y Z x₀ y₀ z₀ _ _ _ _ _ _ _ _ c
  exact twoAxisNormalizedClass_eq_replaceThird k X Y Z x₀ y₀ z₀ c

end Langlands.AlgebraicGeometry.Picard.FieldCubeParameter
