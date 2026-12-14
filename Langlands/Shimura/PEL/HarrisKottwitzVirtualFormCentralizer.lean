import Langlands.Shimura.PEL.HarrisKottwitzVirtualFormComparison
import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeCommutantProof

/-! # Comparing alternating forms inside the regular centralizer -/

noncomputable section

open NumberField Langlands.CentralSimple
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
namespace VirtualForms
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ}
  (D : CentralSimpleUnitaryData E K A n) (γ : D.rationalInvolution.similitudes)
  (hD : D.IsDivision)

local notation "g" => ((D.rationalInvolution.underlyingUnit γ) : A)
local notation "S" => D.similitudeSubfield γ

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem regular_centralizer_mem (hD : D.IsDivision) (hreg : IsRegularRational D γ) (x : A) :
    x ∈ S ↔ x ∈ Subalgebra.centralizer ℚ {g} := by
  let := D.divisionRingOfIsDivision hD
  let := D.finite
  let := D.central
  let := D.simple
  rw [Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hx
    exact (Algebra.commute_of_mem_adjoin_self hx).eq
  · intro hx
    obtain ⟨c, hc⟩ := Langlands.JacquetLanglands.exists_sum_pow_of_commute_regular_division K A
      (a := g) (b := x) hreg hx.symm
    rw [hc]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _
      (pow_mem (Algebra.subset_adjoin (Set.mem_singleton g)) _) (c i)

private def centralizerEquiv (hD : D.IsDivision) (hreg : IsRegularRational D γ) :
    letI := D.similitudeSubfieldField γ hD
    S ≃ₐ[ℚ] Subalgebra.centralizer ℚ {g} := by
  letI := D.similitudeSubfieldField γ hD
  let j := RingHom.toRatAlgHom (S).val.toRingHom
  let f := j.codRestrict (Subalgebra.centralizer ℚ {g}) fun x =>
    (regular_centralizer_mem D γ hD hreg x).mp x.property
  refine AlgEquiv.ofBijective f ⟨fun _ _ h => Subtype.ext (congrArg (fun t : Subalgebra.centralizer ℚ {g} => t.val) h), ?_⟩
  exact fun y => ⟨⟨y.val, (regular_centralizer_mem D γ hD hreg y).mpr y.property⟩, rfl⟩

variable (F : Type) [CommRing F] [Algebra ℚ F]

/-- The inclusion of the scalar extension of the generated field. -/
def inclusion :
    F ⊗[ℚ] S →ₐ[F] F ⊗[ℚ] A := by
  exact Algebra.TensorProduct.map (AlgHom.id F F) (RingHom.toRatAlgHom (S).val.toRingHom)

local notation "j" => inclusion D γ F
local notation "σ" => D.rationalInvolution
local notation "c" => VirtualChange.conjugation D γ hD

omit [IsScalarTower E K A] in
@[simp] theorem inclusion_tmul (r : F) (x : S) :
    j (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℚ] (x : A) := by rfl

omit [IsScalarTower E K A] in
include hD in
private theorem lift_commuting_unit (hreg : IsRegularRational D γ) (z : (F ⊗[ℚ] A)ˣ)
    (hz : Commute z.val (1 ⊗ₜ[ℚ] g)) :
    Function.Injective (j) ∧ ∃ w : (F ⊗[ℚ] S)ˣ, j w.val = z.val := by
  let := D.similitudeSubfieldField γ hD
  let T := Subalgebra.centralizer F {((1 : F) ⊗ₜ[ℚ] g)}
  let e : (F ⊗[ℚ] S) ≃ₐ[F] T :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) (centralizerEquiv D γ hD hreg)).trans
      (baseChangeElementCentralizer F g)
  have he (z : F ⊗[ℚ] S) : j z = (e z).val := by
    induction z using TensorProduct.inductionOn with
    | tmul r x => rfl
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']; rfl
  refine ⟨fun x y h => e.injective (Subtype.ext ((he x).symm.trans (h.trans (he y)))), ?_⟩
  have mem (w : F ⊗[ℚ] A) (hw : Commute w (1 ⊗ₜ[ℚ] g)) : w ∈ T := by
    exact (Subalgebra.mem_centralizer_iff F).mpr fun y hy => by
      rw [Set.mem_singleton_iff.mp hy]; exact hw.symm.eq
  let u : Tˣ := ⟨⟨z.val, mem _ hz⟩, ⟨↑z⁻¹, mem _ hz.units_inv_left⟩,
    Subtype.ext z.val_inv, Subtype.ext z.inv_val⟩
  refine ⟨Units.map e.symm.toMonoidHom u, ?_⟩
  rw [he]
  exact congrArg Subtype.val (e.apply_symm_apply u.val)

variable (B H : LinearMap.BilinForm F (F ⊗[ℚ] A)) [B.IsPerfPair] [H.IsPerfPair]

/-- The relative multiplier of the two forms belongs to the fixed units of
the scalar extension of the regular commutant. -/
theorem exists_fixed_unit (hreg : IsRegularRational D γ) (hb : B.IsAlt) (hh : H.IsAlt)
    (left : ∀ a, ∃ b, (∀ x y, B (a * x) y = B x (b * y)) ∧ ∀ x y, H (a * x) y = H x (b * y))
    (hr : ∀ a : S, ∀ x y, B (x * (1 ⊗ₜ[ℚ] (a : A))) y = B x (y * (1 ⊗ₜ[ℚ] (σ) (a : A))))
    (hg : ∀ x y, H (x * (1 ⊗ₜ[ℚ] g)) y = H x (y * (1 ⊗ₜ[ℚ] (σ) g))) :
    letI := D.similitudeSubfieldField γ hD
    ∃ w : (F ⊗[ℚ] S)ˣ, Algebra.TensorProduct.map (AlgHom.id F F) (c) w.val = w.val ∧
      ∀ x y, B x (y * j w.val) = H x y := by
  let := D.similitudeSubfieldField γ hD
  let d := comparisonUnit B H left
  have hd : Commute d.val (1 ⊗ₜ[ℚ] g) := comparisonUnit_commute B H left _ _
    (hr ⟨g, Algebra.self_mem_adjoin_singleton _ _⟩) hg
  obtain ⟨hj, w, hw⟩ := lift_commuting_unit D γ hD F hreg d hd
  let C := Algebra.TensorProduct.map (AlgHom.id F F) (c)
  have ha (z : F ⊗[ℚ] S) (x y : F ⊗[ℚ] A) : B (x * j z) y = B x (y * j (C z)) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, mul_add, LinearMap.add_apply, ha, hb]
    | tmul r a =>
      rw [show r ⊗ₜ[ℚ] a = r • ((1 : F) ⊗ₜ[ℚ] a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, inclusion_tmul, hr]
      rfl
  refine ⟨w, hj ?_, ?_⟩
  · rw [hw]
    apply comparisonUnit_selfadjoint B H left hb hh
    intro x y
    have h := ha w.val x y
    rw [hw] at h
    exact h
  · intro x y
    rw [hw]
    exact comparisonUnit_spec_right B H left hb hh x y

end VirtualForms
end Langlands.Shimura.PEL.KottwitzPointCount
