import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeCommutant
import Langlands.JacquetLanglands.RegularDivisionParameters
import Langlands.Algebra.BaseChangeElementCentralizer

/-! # Transport of local changes to the regular commutant -/

noncomputable section

open NumberField Langlands.CentralSimple
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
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

theorem harrisKottwitzVirtualChangeCommutant :
    HarrisKottwitzVirtualChangeCommutantStatement D γ hD := by
  let := D.similitudeSubfieldField γ hD
  intro hreg F _ _ b b' h
  obtain ⟨a, z, hz, he⟩ := h
  let T := Subalgebra.centralizer F {((1 : F) ⊗ₜ[ℚ] g)}
  let e : (F ⊗[ℚ] S) ≃ₐ[F] T :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) (centralizerEquiv D γ hD hreg)).trans
      (baseChangeElementCentralizer F g)
  let j := T.val.comp e.toAlgHom
  have jt (r : F) (x : S) : j (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℚ] (x : A) := by
    rfl
  have ji : Function.Injective j := fun _ _ hxy => e.injective (Subtype.ext hxy)
  let c := Algebra.TensorProduct.map (AlgHom.id F F) (VirtualChange.conjugation D γ hD)
  have jc (w : F ⊗[ℚ] S) : j (c w) = D.rationalInvolution.baseChange F (j w) := by
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r x =>
      simp only [c, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, jt,
        AlgebraInvolution.baseChange_tmul]
      rfl
  have mem (w : F ⊗[ℚ] A) (hw : Commute w (1 ⊗ₜ[ℚ] g)) : w ∈ T := by
    exact (Subalgebra.mem_centralizer_iff F).mpr fun y hy => by
      rw [Set.mem_singleton_iff.mp hy]; exact hw.symm.eq
  let u : Tˣ := ⟨⟨z.val, mem _ hz⟩, ⟨↑z⁻¹, mem _ hz.units_inv_left⟩,
    Subtype.ext z.val_inv, Subtype.ext z.inv_val⟩
  let w := Units.map e.symm.toMonoidHom u
  have jw : j w.val = z.val := congrArg Subtype.val (e.apply_symm_apply u.val)
  refine ⟨a, w, ji ?_⟩
  rw [map_smul, map_mul, map_mul, jt, jt, jc, jw]
  exact he

end Langlands.Shimura.PEL.KottwitzPointCount
