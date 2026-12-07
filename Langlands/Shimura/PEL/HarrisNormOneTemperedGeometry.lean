import Langlands.Shimura.PEL.HarrisFiniteVectorsNontrivial
import Langlands.Shimura.PEL.HarrisKottwitzComponents
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling

/-! # The centre and connected components of the norm-one Harris group -/

noncomputable section

open Algebra NumberField

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ

omit [IsScalarTower E F A] in
/-- Every central point of the norm-one group is central in the full group. -/
theorem mem_center_of_mem_center_normOne (z : G₁) (hz : z ∈ Subgroup.center G₁) :
    z.val ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro g
  let r := scalarPoint σ (scale σ g)
  let x := normalized σ g
  have hg : r * x.val = g := scalarPoint_mul_normalized σ g
  have hr : z.val * r = r * z.val :=
    Subgroup.mem_center_iff.mp (scalarCentral σ (scale σ g)).property z.val
  have hx : x.val * z.val = z.val * x.val :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hz x)
  rw [← hg, mul_assoc, hx, ← mul_assoc, ← hr, mul_assoc]

include C in
/-- The centre of the full norm-one group is compact in its real point topology. -/
theorem isCompact_center_normOne : IsCompact (Subgroup.center G₁ : Set G₁) := by
  have : Module.Finite ℚ A := D.finite_rat
  have : T2Space G₁ := t2Space_normOne σ
  have hclosed : IsClosed (Subgroup.center G₁ : Set G₁) := by
    rw [← Subgroup.centralizer_univ]
    exact Set.isClosed_centralizer Set.univ
  let inclusion := (isClosed_normOne σ).isClosedEmbedding_subtypeVal
  apply inclusion.isEmbedding.isCompact_iff.mpr
  refine (isCompact_archimedeanCentralizer_inf_normOne D C).of_isClosed_subset
    (inclusion.isClosed_iff_image_isClosed.mp hclosed) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨mem_archimedeanCentralizer_of_mem_center D C z.val
    (mem_center_of_mem_center_normOne D z hz), z.property⟩

omit [IsScalarTower E F A] in
/-- The multiplier of a norm-one point is one of the two signs. -/
theorem multiplier_eq_one_or_neg_one_normOne (g : G₁) :
    multiplier σ g.val = 1 ∨ multiplier σ g.val = -1 := by
  have hunit : multiplier σ g.val ^ 2 = 1 := g.property
  have hsquare : (multiplier σ g.val : ℝ) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun r : ℝˣ => (r : ℝ)) hunit
  exact (sq_eq_one_iff.mp hsquare).imp Units.ext Units.ext

include C in
/-- The connected component of a norm-one point is its multiplier fibre. -/
theorem connectedComponent_normOne (g : G₁) :
    connectedComponent g = {x : G₁ | multiplier σ x.val = multiplier σ g.val} := by
  have : Module.Finite ℚ A := D.finite_rat
  let m (x : G₁) := multiplier σ x.val
  have hm : Continuous m :=
    (AlgebraInvolution.Points.continuous_multiplier σ ℝ).comp continuous_subtype_val
  have hcompl : {x : G₁ | m x = m g}ᶜ = {x : G₁ | m x = -m g} := by
    ext x
    change m x ≠ m g ↔ m x = -m g
    rcases multiplier_eq_one_or_neg_one_normOne D x with hx | hx <;>
      rcases multiplier_eq_one_or_neg_one_normOne D g with hg | hg <;> simp [m, hx, hg]
  have hclopen : IsClopen {x : G₁ | m x = m g} := by
    refine ⟨isClosed_eq hm continuous_const, isClosed_compl_iff.mp ?_⟩
    rw [hcompl]
    exact isClosed_eq hm continuous_const
  refine (hclopen.connectedComponent_subset rfl).antisymm ?_
  intro x hx
  have hker : multiplier σ (g.val⁻¹ * x.val) = 1 := by
    change multiplier σ x.val = multiplier σ g.val at hx
    rw [map_mul, map_inv, hx, inv_mul_cancel]
  obtain ⟨γ, hγ, hγ₀, hγ₁, hγm⟩ := exists_multiplierOne_curve D C _ hker
  let path (t : ℝ) : G₁ := ⟨g.val * γ t, by
    change multiplier σ (g.val * γ t) ^ 2 = 1
    rw [map_mul, hγm, mul_one]
    exact g.property⟩
  have hpath : Continuous path := (continuous_const.mul hγ).subtype_mk _
  apply (isPreconnected_range hpath).subset_connectedComponent
  · exact ⟨0, Subtype.ext (by change g.val * γ 0 = g.val; rw [hγ₀, mul_one])⟩
  · exact ⟨1, Subtype.ext (by change g.val * γ 1 = x.val; rw [hγ₁, mul_inv_cancel_left])⟩

include C in
/-- The norm-one group has finitely many connected components, at most two. -/
theorem connectedComponents_normOne_finite :
    Finite (ConnectedComponents G₁) ∧ Nat.card (ConnectedComponents G₁) ≤ 2 := by
  classical
  let negative : G₁ :=
    if h : ∃ g : G₁, multiplier σ g.val = -1 then h.choose else 1
  let representatives : Bool → ConnectedComponents G₁ :=
    fun b => cond b (ConnectedComponents.mk negative) (ConnectedComponents.mk 1)
  have hsurj : Function.Surjective representatives := by
    intro c
    obtain ⟨g, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases multiplier_eq_one_or_neg_one_normOne D g with hg | hg
    · refine ⟨false, (ConnectedComponents.coe_eq_coe'.mpr ?_).symm⟩
      rw [connectedComponent_normOne D C 1]
      exact hg.trans (map_one (multiplier σ)).symm
    · have hneg : ∃ g : G₁, multiplier σ g.val = -1 := ⟨g, hg⟩
      have hμ : multiplier σ negative.val = -1 := by
        simp only [negative, dite_eq_left hneg, hneg.choose_spec]
      refine ⟨true, (ConnectedComponents.coe_eq_coe'.mpr ?_).symm⟩
      rw [connectedComponent_normOne D C negative]
      exact hg.trans hμ.symm
  exact ⟨Finite.of_surjective representatives hsurj, by
    simpa using Nat.card_le_card_of_surjective representatives hsurj⟩

end Langlands.Shimura.KottwitzReal
