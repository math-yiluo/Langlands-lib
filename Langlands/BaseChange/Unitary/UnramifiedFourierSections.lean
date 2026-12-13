import Langlands.BaseChange.Unitary.UnramifiedFourierJacquetTest
import Langlands.BaseChange.Unitary.UnramifiedFourierLaurent
import Langlands.BaseChange.Unitary.UnramifiedNormalizedFamily

/-! # Fixed spaces in the compact realization of principal series -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries.FourierImage

open CompactSections

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
variable {M : RationalBorelModel k B} {H : OpenSubgroup G}

abbrev Fixed (H : OpenSubgroup G) (χ : B.UnitaryParameters) :=
  fixedVectors (B.principalSeries χ.val).representation H.toSubgroup

/-- Evaluation on the level, restricted to the fixed space. -/
def row (H : OpenSubgroup G) (χ : B.UnitaryParameters) (κ : B.level.subgroup) :
    Module.Dual ℂ (Fixed H χ) := (ev χ.val κ).comp (Fixed H χ).subtype

theorem row_ext (hI : UnramifiedBorelIwasawaDecomposition M) (χ : B.UnitaryParameters)
    {f g : Fixed H χ} (h : ∀ κ, row H χ κ f = row H χ κ g) : f = g :=
  Subtype.ext (principalSeries_eq_of_eval_level hI h)

theorem span_rows (hI : UnramifiedBorelIwasawaDecomposition M) (χ : B.UnitaryParameters)
    [Module.Finite ℂ (Fixed H χ)] (ℓ : Module.Dual ℂ (Fixed H χ)) :
    ℓ ∈ Submodule.span ℂ (Set.range (row H χ)) := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range (row H χ))), Submodule.mem_dualAnnihilator]
  intro x hx
  have hx0 : x = 0 := by
    apply row_ext hI χ
    intro κ
    rw [map_zero]
    exact (Submodule.mem_dualCoannihilator x).mp hx _
      (Submodule.subset_span (Set.mem_range_self κ))
  rw [hx0, map_zero]

private theorem extend_fixed (hI : UnramifiedBorelIwasawaDecomposition M) (hB : B.IsIwasawa)
    (hH : H.toSubgroup ≤ B.level.subgroup) (χ ψ : B.UnitaryParameters) (f : Fixed H χ) :
    ∃ g : Fixed H ψ, ∀ κ, row H ψ κ g = row H χ κ f := by
  obtain ⟨g, hg⟩ := extend M hB f.val ψ.val
  have h : g ∈ Fixed H ψ := by
    intro a
    apply principalSeries_eq_of_eval_level hI
    intro κ
    exact (hg (κ * (⟨a.val, hH a.property⟩ : B.level.subgroup))).trans
      ((congrArg (fun z => B.eval χ.val z κ) (f.property a)).trans (hg κ).symm)
  exact ⟨⟨g, h⟩, hg⟩

/-- Identify two fixed spaces without changing the functions on the level. -/
theorem exists_flat (hI : UnramifiedBorelIwasawaDecomposition M) (hB : B.IsIwasawa)
    (hH : H.toSubgroup ≤ B.level.subgroup) (χ ψ : B.UnitaryParameters) :
    ∃ e : Fixed H χ ≃ₗ[ℂ] Fixed H ψ, ∀ κ f, row H ψ κ (e f) = row H χ κ f := by
  choose a ha using extend_fixed hI hB hH χ ψ
  choose b hb using extend_fixed hI hB hH ψ χ
  refine ⟨{ toFun := a, invFun := b
            left_inv := fun f => row_ext hI χ fun κ => (hb _ κ).trans (ha _ κ)
            right_inv := fun f => row_ext hI ψ fun κ => (ha _ κ).trans (hb _ κ)
            map_add' := ?_, map_smul' := ?_ }, fun κ f => ha f κ⟩
  · intro f g
    apply row_ext hI ψ
    intro κ
    rw [ha, map_add, map_add, ha, ha]
  · intro c f
    apply row_ext hI ψ
    intro κ
    rw [ha, map_smul, map_smul, ha, RingHom.id_apply]

variable {χ₀ : B.UnitaryParameters} (e : ∀ χ : B.UnitaryParameters, Fixed H χ₀ ≃ₗ[ℂ] Fixed H χ)
  (he : ∀ χ κ f, row H χ κ (e χ f) = row H χ₀ κ f)

/-- A compact section at a specified parameter. -/
def sectionMap (χ : B.UnitaryParameters) : Fixed H χ₀ →ₗ[ℂ] B.principalSeries χ.val :=
  (Fixed H χ).subtype.comp (e χ).toLinearMap

include he in
theorem eval_section (hI : UnramifiedBorelIwasawaDecomposition M)
    (V : B.UnitaryParameters → Fixed H χ₀)
    (hV : ∀ κ, (fun χ => row H χ₀ κ (V χ)) ∈ laurent B) (g : G) :
    (fun χ => ev χ.val g (sectionMap e χ (V χ))) ∈ laurent B := by
  obtain ⟨p, hp, κ, hκ, rfl⟩ := hI g
  let t := B.borel.projection ⟨p, hp⟩
  have heq : (fun χ => ev χ.val (p * κ) (sectionMap e χ (V χ))) =
      (fun _ => (B.borel.halfModulus t : ℂ)) *
      (fun χ : B.UnitaryParameters => (χ.val.toMonoidHom t : ℂ)) *
      (fun χ => row H χ₀ ⟨κ,hκ⟩ (V χ)) := by
    funext χ
    rw [Pi.mul_apply, Pi.mul_apply, ← he χ]
    have hc := B.trivialRadical.normalizedInductionFunctor_covariant_P
      χ.val.smoothCharacter.toSmoothRep (sectionMap e χ (V χ)) ⟨p, hp⟩ κ
    refine hc.trans ?_
    change (((1 : ℂ) * (B.borel.halfModulus t : ℂ)) • ((χ.val.toMonoidHom t : ℂ) •
      row H χ ⟨κ,hκ⟩ (e χ (V χ)))) = _
    rw [one_mul, smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [heq]
  exact (laurent B).mul_mem ((laurent B).mul_mem ((laurent B).algebraMap_mem _) (monomial t))
    (hV _)

end Langlands.BaseChange.Unitary.PrincipalSeries.FourierImage
