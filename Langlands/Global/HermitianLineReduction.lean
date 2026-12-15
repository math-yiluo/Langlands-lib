import Langlands.Global.HermitianFrameLine
import Langlands.Global.HermitianReducedFrameColumns

/-! # Compact reduction for isometries of a Hermitian line -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

section Columns
variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (τ : AlgebraInvolution R D) (d : D)
    (u : Dˣ) (hu : τ u.val * d * u.val = d)
local notation "L" => lineMultiplication R u
local notation "I" => LinearEquiv.refl R D

private theorem line_restrictions :
    (∃ e, IsFrameRestriction e (frameLineIsometry τ d u hu).val ((L).prodCongr I)) ∧
    (∃ e, IsFrameRestriction e (frameLineIsometry τ d u hu).val ((I).prodCongr L)) := by
  let e := ((LinearEquiv.prodAssoc R D D D).symm.trans
    ((LinearEquiv.prodComm R D D).prodCongr I)).trans (LinearEquiv.prodAssoc R D D D)
  let l := (I).prodCongr (LinearEquiv.prodComm R D D)
  exact ⟨⟨e,fun _ => rfl,fun x d => Prod.ext (mul_assoc u.val x.1 d).symm rfl⟩,
    ⟨l.trans e,fun _ => rfl,fun x d => Prod.ext rfl (mul_assoc u.val x.2 d).symm⟩⟩

end Columns
variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology
variable [IsSimpleRing B]
local notation "a₁" => (1 : ℝ) ⊗ₜ[ℚ] (a:B)
local notation "a₂" => (1 : Af) ⊗ₜ[ℚ] (a:B)
local notation "S" => σ.baseChange ℝ
local notation "W" => σ.baseChange Af
local notation "Y" => (A × A)
local notation "Yf" => (Bf × Bf)

private theorem double_preserving (ha : IsUnit (a:B)) (u : Aˣ) (v : Bfˣ)
    (hu : S u.val * a₁ * u.val = a₁) (hv : W v.val * a₂ * v.val = a₂)
    {d : ℕ} (b : Basis (Fin d) ℚ (B × B)) :
    MeasurePreserving (Prod.map (fun x : Y => (u.val*x.1,u.val*x.2))
      (fun x : Yf => (v.val*x.1,v.val*x.2))) (columnHaar b) (columnHaar b) := by
  let G : adelicFrameUnitary σ a := (frameLineIsometry S a₁ u hu,frameLineIsometry W a₂ v hv)
  let β := finBasis ℚ (B × B × B)
  have hm := measurePreserving_splitFrameAction β σ a (realUnitaryAction σ a G⁻¹)
    (finiteUnitaryAction σ a G⁻¹) (adelicUnitaryAction_isometry σ a G⁻¹).1
    (adelicUnitaryAction_isometry σ a G⁻¹).2 ha
  obtain ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩ := line_restrictions S a₁ u hu
  obtain ⟨⟨_,k₁⟩,⟨_,k₂⟩⟩ := line_restrictions W a₂ v hv
  exact (h₁.paired_measurePreserving k₁ (columnHaar b) (frameHaar β) hm).comp
    (h₂.paired_measurePreserving k₂ (columnHaar b) (frameHaar β) hm)

private theorem short_line (ha : IsUnit (a:B)) (hdiv : ∀ x : B, x ≠ 0 → IsUnit x) :
    ∃ (U : Set A) (J : Set Bf), IsCompact U ∧ IsCompact J ∧ ∀ (u : Aˣ) (v : Bfˣ),
    S u.val * a₁ * u.val = a₁ → W v.val * a₂ * v.val = a₂ → ∃ t : Bˣ,
    u.val * (1 ⊗ₜ[ℚ] t.val) ∈ U ∧ v.val * (1 ⊗ₜ[ℚ] t.val) ∈ J := by
  let b := finBasis ℚ (B × B)
  obtain ⟨C,R,hc,_,h⟩ := exists_adelic_short_columns b hdiv
  have hr := isCompact_closedBall (0 : Y) R
  refine ⟨_,_,(hr.image continuous_fst).union (hr.image continuous_snd),
    (hc.image continuous_fst).union (hc.image continuous_snd),?_⟩
  intro u v hu hv
  let g := (lineMultiplication ℝ u).prodCongr (lineMultiplication ℝ u)
  let l := (lineMultiplication Af v).prodCongr (lineMultiplication Af v)
  let k : Yf ≃ₜ+ Yf := {
    toAddEquiv := l.toAddEquiv
    continuous_toFun := IsModuleTopology.continuous_of_linearMap l.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap l.symm.toLinearMap }
  obtain ⟨s,x,y,hs,hx,hf,_,hx',_⟩ := h g k (double_preserving σ a ha u v hu hv b)
  have hxr : g (columnAtReal x) ∈ Metric.closedBall (0 : Y) R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (le_mul_of_one_le_left (norm_nonneg _) hs).trans hx'
  by_cases he : x.1 = 0
  · have hn : x.2 ≠ 0 := fun hz => hx.1 (Prod.ext he hz)
    exact ⟨(hdiv _ hn).unit,Or.inr (mem_image_of_mem _ hxr),Or.inr (mem_image_of_mem _ hf)⟩
  · exact ⟨(hdiv _ he).unit,Or.inl (mem_image_of_mem _ hxr),Or.inl (mem_image_of_mem _ hf)⟩

omit [IsSimpleRing B] [Module.Finite ℚ B] in
private theorem value_line (R : Type) [CommRing R] [Algebra ℚ R] (u : R ⊗[ℚ] B)
    (hu : σ.baseChange R u * (1 ⊗ₜ[ℚ] (a:B)) * u = (1 ⊗ₜ[ℚ] (a:B))) (t : B) :
    σ.baseChange R (u * (1 ⊗ₜ[ℚ] t)) * (1 ⊗ₜ[ℚ] (a:B)) * (u * (1 ⊗ₜ[ℚ] t)) =
    1 ⊗ₜ[ℚ] (σ t * a * t) := by
  rw [(σ.baseChange R).apply_mul,mul_assoc ((σ.baseChange R) (1 ⊗ₜ[ℚ] t)),
    mul_assoc ((σ.baseChange R) (1 ⊗ₜ[ℚ] t)),← mul_assoc _ u,hu]
  simp [AlgebraInvolution.baseChange_tmul,Algebra.TensorProduct.tmul_mul_tmul,mul_assoc]

/-- A compact box of algebra elements contains a simultaneous right rational
translate of each real and finite pair of line multipliers. -/
def HasCompactLineReduction : Prop :=
  ∃ (U : Set A) (J : Set Bf), IsCompact U ∧ IsCompact J ∧ ∀ (u : Aˣ) (v : Bfˣ),
    S u.val * a₁ * u.val = a₁ → W v.val * a₂ * v.val = a₂ → ∃ t : Bˣ,
    σ t.val * a * t.val = a ∧ u.val * (1 ⊗ₜ[ℚ] t.val) ∈ U ∧ v.val * (1 ⊗ₜ[ℚ] t.val) ∈ J

theorem hasCompactLineReduction (ha : IsUnit (a:B)) (hdiv : ∀ x : B, x ≠ 0 → IsUnit x) :
    HasCompactLineReduction σ a := by
  obtain ⟨U,J,hU,hJ,h⟩ := short_line σ a ha hdiv
  let f := fun x : A => S x * a₁ * x
  let g := fun x : Bf => W x * a₂ * x
  have hf : Continuous f := by
    have hs : Continuous (S).linear := IsModuleTopology.continuous_of_linearMap (S).linear
    unfold f; fun_prop
  have hg : Continuous g := by
    have hs : Continuous (W).linear := IsModuleTopology.continuous_of_linearMap (W).linear
    unfold g; fun_prop
  let D := {x : B | (1:ℝ) ⊗ₜ[ℚ] x ∈ f '' U ∧ (1:Af) ⊗ₜ[ℚ] x ∈ g '' J ∧
    ∃ d : Bˣ, σ d.val * a * d.val = x}
  have hd : D.Finite := (finite_rational_levels (hU.image hf) (hJ.image hg)).subset
    (fun _ hx => ⟨hx.1,hx.2.1⟩)
  choose d hd' using (show ∀ x : D, ∃ t : Bˣ, σ t.val * a * t.val = x.val from
    fun x => x.property.2.2)
  let : Fintype D := hd.fintype
  let C := range (fun x : D => (↑(d x)⁻¹ : B))
  have hC : C.Finite := finite_range _
  have hr : IsCompact ((fun x : B => (1:ℝ) ⊗ₜ[ℚ] x) '' C) := (hC.image _).isCompact
  have hj : IsCompact ((fun x : B => (1:Af) ⊗ₜ[ℚ] x) '' C) := (hC.image _).isCompact
  refine ⟨_,_,hU.mul hr,hJ.mul hj,?_⟩
  intro u v hu hv
  obtain ⟨t,h₁,h₂⟩ := h u v hu hv
  let x : D := ⟨σ t.val * a * t.val,⟨_,h₁,value_line σ a ℝ _ hu _⟩,
    ⟨_,h₂,value_line σ a Af _ hv _⟩,t,rfl⟩
  have he : σ t.val * a * t.val = σ (d x).val * a * (d x).val := (hd' x).symm
  have hm : (↑(d x)⁻¹ : B) ∈ C := ⟨x,rfl⟩
  refine ⟨t * (d x)⁻¹,?_,⟨_,h₁,_,mem_image_of_mem _ hm,?_⟩,⟨_,h₂,_,mem_image_of_mem _ hm,?_⟩⟩
  · rw [Units.val_mul,σ.apply_mul,mul_assoc (σ (↑(d x)⁻¹ : B)),
      mul_assoc (σ (↑(d x)⁻¹ : B)),← mul_assoc _ t.val,he]
    have hcancel : σ (↑(d x)⁻¹ : B) * σ (d x).val = 1 := by
      rw [← σ.apply_mul,Units.mul_inv,σ.apply_one]
    simp only [← mul_assoc,hcancel,one_mul]
    rw [mul_assoc,Units.mul_inv,mul_one]
  · simp [mul_assoc,Algebra.TensorProduct.tmul_mul_tmul]
  · simp [mul_assoc,Algebra.TensorProduct.tmul_mul_tmul]

end Langlands.Global.WeilSiegel
