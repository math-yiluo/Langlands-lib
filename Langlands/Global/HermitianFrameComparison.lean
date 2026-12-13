import Langlands.Global.HermitianFiniteTest
import Langlands.Global.SimilitudeRealCentralLieSplitting
import Langlands.BaseChange.FiniteAlgebraAnalyticNorm

/-! # The two stabilizer comparisons for a symmetric coefficient -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct ENNReal Langlands.Shimura.AlgebraInvolution

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)

local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B

private theorem range_sub_id : LinearMap.range (σ.linear - LinearMap.id) = σ.rationalSkew := by
  ext x
  rw [mem_rationalSkew_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    change σ.linear (σ.linear y - y) = -(σ.linear y - y)
    rw [map_sub, σ.involutive y, neg_sub]
  · intro hx
    refine ⟨-((2 : ℚ)⁻¹ • x), ?_⟩
    change σ.linear (-((2 : ℚ)⁻¹ • x)) - -((2 : ℚ)⁻¹ • x) = x
    rw [map_neg, map_smul, show σ.linear x = -x from hx, smul_neg, neg_neg, sub_neg_eq_add,
      ← smul_add, ← two_smul ℚ x, inv_smul_smul₀ two_ne_zero]

variable [Module.Finite ℚ B] [IsSimpleRing B]

/-- Multiplication by a central skew unit interchanges symmetric and skew elements. -/
theorem finrank_rationalLevels (hσ : σ.IsSecondKind) :
    finrank ℚ (rationalLevels σ) = finrank ℚ σ.rationalSkew := by
  obtain ⟨z, hz, hm⟩ := hσ
  let t : RationalCenter B := ⟨z - σ z, Subring.sub_mem _ hz (σ.apply_mem_center hz)⟩
  have ht : t ≠ 0 := fun h => hm (sub_eq_zero.mp (congrArg Subtype.val h)).symm
  have hu : IsUnit (t : B) := (isUnit_iff_ne_zero.mpr ht).map (algebraMap (RationalCenter B) B)
  have hs : σ (t : B) = -(t : B) := by
    change σ.linear (z - σ.linear z) = -(z - σ.linear z)
    rw [map_sub, σ.involutive z, neg_sub]
  have hflip (x : B) : σ ((t : B) * x) = -((t : B) * σ x) := by
    rw [σ.apply_mul, hs, mul_neg, (Subring.mem_center_iff.mp t.2) (σ x)]
  have hsym (x : B) : x ∈ rationalLevels σ ↔ σ x = x := sub_eq_zero
  let f := LinearMap.mulLeft ℚ (t : B)
  have hf : Function.Injective f := by
    obtain ⟨u, hu⟩ := hu
    change Function.Injective fun x : B => (t : B) * x
    rw [← hu]
    exact (Units.mulLeft u).injective
  let g : rationalLevels σ →ₗ[ℚ] σ.rationalSkew := f.restrict fun x hx =>
    (σ.mem_rationalSkew_iff _).mpr ((hflip x).trans (by rw [(hsym x).mp hx]; rfl))
  let k : σ.rationalSkew →ₗ[ℚ] rationalLevels σ := f.restrict fun x hx =>
    (hsym _).mpr ((hflip x).trans (by rw [(σ.mem_rationalSkew_iff x).mp hx, mul_neg, neg_neg]; rfl))
  exact le_antisymm
    (g.finrank_le_finrank_of_injective fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))
    (k.finrank_le_finrank_of_injective fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))

/-- The free algebra coordinate has twice the real dimension of the skew coordinate. -/
theorem finrank_real_eq_twice_skew (hσ : σ.IsSecondKind) :
    finrank ℝ A = 2 * finrank ℝ σ.realSkew := by
  have hr := (σ.linear - LinearMap.id).finrank_range_add_finrank_ker
  rw [range_sub_id] at hr
  change finrank ℚ σ.rationalSkew + finrank ℚ (rationalLevels σ) = finrank ℚ B at hr
  rw [finrank_rationalLevels σ hσ, ← two_mul] at hr
  let b := ((finBasis ℚ σ.rationalSkew).baseChange ℝ).map
    (Submodule.toBaseChange.toLinearEquiv ℝ σ.rationalSkew)
  rw [finrank_baseChange, ← σ.rationalSkew_baseChange_real, finrank_eq_card_basis b,
    Fintype.card_fin, hr]

/-- The real diagonal part of the Hermitian form. -/
def realLineValue (a : rationalLevels σ) (x : A) : A :=
  σ.baseChange ℝ x * realLevel σ a * x

omit [Module.Finite ℚ B] [IsSimpleRing B] in
theorem realLineValue_symmetric (a : rationalLevels σ) (x : A) :
    σ.baseChange ℝ (realLineValue σ a x) = realLineValue σ a x := by
  simp [realLineValue, realLevel_symmetric, mul_assoc]

omit [Module.Finite ℚ B] [IsSimpleRing B] in
theorem realLineValue_smul (a : rationalLevels σ) (r : ℝ) (x : A) :
    realLineValue σ a (r • x) = r ^ 2 • realLineValue σ a x := by
  simp only [realLineValue, apply_smul, smul_mul_assoc, mul_smul_comm, smul_smul, sq]

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : MeasurableSpace Bf := borel _

variable (a : rationalLevels σ) (L : Submodule ℤ B)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (m : rationalLevels σ → ℝ) (c : ℝ)
    (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    (f : (ℝ ⊗[ℚ] B) → (ℝ ⊗[ℚ] B)ˣ → (ℝ ⊗[ℚ] B) → ℂ) (κ : (ℝ ⊗[ℚ] B) → ℂ)

/-- The modulated discrepancy for three algebra coordinates, with the finite box test
and a separated real chart test. The power is half the ambient real dimension. -/
def frameSum (t : ℝˣ) (u : Dual ℝ A) : ℂ :=
  chartLevelSum (frameWeight σ L ν m c) (σ.baseChange ℝ) (realLineValue σ a)
    σ.realSkew.subtype dx dw dy (realLevel σ) f κ (3 * finrank ℝ σ.realSkew) t u

/-- A uniform modulation and dilation bound for the box test suffices to compare
both indicated masses with the same ambient mass. -/
theorem masses_eq_of_frameSum [Submodule.IsLattice ℚ L] [dx.IsAddHaarMeasure]
    [dw.IsAddHaarMeasure] [dy.IsMulLeftInvariant] (hσ : σ.IsSecondKind) (h1 : (1 : B) ∈ L)
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)
    (ha : (1, 0, 0) ∈ (ν a).support) (hz : (0, 1, 0) ∈ (ν 0).support)
    (hfa : ν a (frameBox L) ≠ ∞) (hfz : ν 0 (frameBox L) ≠ ∞)
    (hf : (∫ x, ∫ w, ∫ y, f x y w ∂dy ∂dw ∂dx) = 1)
    (hκ : HasCompactSupport κ) (hc : ContinuousAt κ 0) (h0 : κ 0 ≠ 0)
    {M : ℝ} (hM : ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u,
      ‖frameSum σ a L ν m c dx dw dy f κ t u‖ ≤ M) : m a = c ∧ m 0 = c := by
  have hd := finrank_real_eq_twice_skew σ hσ
  have hp : 0 < finrank ℝ σ.realSkew := by
    have hb : 0 < finrank ℝ A := by rw [finrank_baseChange]; exact finrank_pos
    omega
  obtain ⟨K, hK, hw⟩ := frameWeight_compact σ L ν m c a hν
  apply masses_eq_of_frameWeight_eq_zero σ L ν m c h1 a ha hz hfa hfz
  refine rationalWeight_eq_zero_of_chartLevelSum σ (frameWeight σ L ν m c)
    (realLineValue σ a) σ.realSkew.subtype dx dw dy f κ hd hp rfl
    (realLineValue_symmetric σ a) (fun u => u.property) (realLineValue_smul σ a)
    hf hK hw hκ hc h0 (M := M) ?_
  rw [show finrank ℝ σ.realSkew + 2 * finrank ℝ σ.realSkew = 3 * finrank ℝ σ.realSkew by omega]
  exact hM

end Langlands.Global.WeilSiegel
