import Langlands.Algebra.HarishChandra.CartanAutomorphismRootCharacter
import Langlands.Algebra.HarishChandra.ReductiveCartanWeightTransport
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

open LieAlgebra LieModule

namespace Langlands.Algebra.HarishChandra

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [IsKilling ℂ (L ⧸ center ℂ L)] [IsKilling ℂ (derivedSeries ℂ L 1)]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [(derivedCartan H).IsCartanSubalgebra]

local notation "D" => derivedSeries ℂ L 1
local notation "J" => derivedCartan H
local notation "P" => IsKilling.rootSystem (J)

/-- A derived root viewed as a covector on the full Cartan. -/
def liftedDerivedRoot (i : (J).root) : H →ₗ[ℂ] ℂ :=
  ((P).root i).comp (derivedCartanProjection H).toLinearMap

@[simp]
theorem liftedDerivedRoot_apply (i : (J).root) (x : H) :
    liftedDerivedRoot i x = (P).root i (derivedCartanProjection H x) := rfl

theorem liftedDerivedRoot_injective :
    Function.Injective (liftedDerivedRoot (H := H)) := by
  intro i j h
  apply (P).root.injective
  ext x
  have he := LinearMap.congr_fun h (derivedCartanInclusion H x)
  simpa only [liftedDerivedRoot_apply, derivedCartanProjection_inclusion] using he

theorem liftedDerivedRoot_ne_zero (i : (J).root) : liftedDerivedRoot i ≠ 0 := by
  intro h
  apply (P).ne_zero i
  ext x
  have he := LinearMap.congr_fun h (derivedCartanInclusion H x)
  simpa only [liftedDerivedRoot_apply, derivedCartanProjection_inclusion, LinearMap.zero_apply]
    using he

theorem mem_weightSpace_liftedDerivedRoot (i : (J).root) {v : D}
    (hv : v ∈ rootSpace (J) i.1) : (v : L) ∈ weightSpace L (⇑(liftedDerivedRoot i)) := by
  have hv' : v ∈ weightSpace (D) (i.1 : J → ℂ) :=
    (mem_weightSpace _ _).mpr fun x => IsKilling.lie_eq_smul_of_mem_rootSpace hv x
  exact mem_weightSpace_of_mem_derived_weightSpace H hv'

private theorem liftedDerivedRoot_weightSpace_ne_bot (i : (J).root) :
    weightSpace L (⇑(liftedDerivedRoot i)) ≠ ⊥ := by
  obtain ⟨v, hv, hne⟩ := i.1.exists_ne_zero
  have hmem := mem_weightSpace_liftedDerivedRoot i hv
  intro h
  have hz : (v : L) = 0 := by simpa only [h, LieSubmodule.mem_bot] using hmem
  exact hne (Subtype.ext hz)

namespace CartanWeightBasis

variable (c : CartanWeightBasis H ι)

/-- The index of a derived root in a weight basis of the full algebra. -/
def liftedDerivedRootIndex (i : (J).root) : ι :=
  (c.exists_index (liftedDerivedRoot i) (liftedDerivedRoot_ne_zero i)
    (liftedDerivedRoot_weightSpace_ne_bot i)).choose

@[simp]
theorem weight_liftedDerivedRootIndex (i : (J).root) :
    c.weight (c.liftedDerivedRootIndex i) = liftedDerivedRoot i :=
  (c.exists_index (liftedDerivedRoot i) (liftedDerivedRoot_ne_zero i)
    (liftedDerivedRoot_weightSpace_ne_bot i)).choose_spec

private theorem weight_ne_zero_liftedDerivedRootIndex (i : (J).root) :
    c.weight (c.liftedDerivedRootIndex i) ≠ 0 :=
  c.weight_liftedDerivedRootIndex i ▸ liftedDerivedRoot_ne_zero i

private theorem exists_liftedDerivedRoot_of_weight_ne_zero (j : ι) (hj : c.weight j ≠ 0) :
    ∃ i : (J).root, liftedDerivedRoot i = c.weight j := by
  have hα : (c.weight j : H → ℂ) ≠ 0 := fun h => hj (LinearMap.ext (congrFun h))
  let v : D := ⟨c.basis j, mem_derived_of_mem_nonzero_weightSpace H hα (c.mem j)⟩
  have hv : v ≠ 0 := fun h => c.basis.ne_zero j (congrArg (fun w : D => (w : L)) h)
  let β : J → ℂ := (c.weight j : H → ℂ) ∘ derivedCartanInclusion H
  have hβ : v ∈ weightSpace (D) β := mem_derived_weightSpace_of_mem_weightSpace H (c.mem j)
  have hres : β ∘ derivedCartanProjection H = (c.weight j : H → ℂ) :=
    weight_comp_derivedCartanInclusion_projection H (c.mem j) hv
  have hgen : v ∈ genWeightSpace (D) β := weightSpace_le_genWeightSpace _ _ hβ
  let μ : Weight ℂ (J) (D) :=
    ⟨β, fun h => hv (by simpa only [h, LieSubmodule.mem_bot] using hgen)⟩
  have hμ : μ.IsNonZero := by
    change β ≠ 0
    intro h
    apply hα
    rw [← hres, h]
    rfl
  let i : (J).root := ⟨μ, by simpa [LieSubalgebra.root] using hμ⟩
  refine ⟨i, LinearMap.ext fun x => ?_⟩
  change (β ∘ derivedCartanProjection H) x = c.weight j x
  rw [hres]

/-- The roots of the derived Cartan index the nonzero weights in the full
    Cartan weight basis. -/
def liftedDerivedRootEquiv : (J).root ≃ {j : ι // c.weight j ≠ 0} :=
  Equiv.ofBijective
    (fun i => ⟨c.liftedDerivedRootIndex i, c.weight_ne_zero_liftedDerivedRootIndex i⟩)
    ⟨fun i j h => liftedDerivedRoot_injective (by
      rw [← c.weight_liftedDerivedRootIndex i, ← c.weight_liftedDerivedRootIndex j]
      exact congrArg (fun z : {j : ι // c.weight j ≠ 0} => c.weight z.1) h),
      fun ⟨j, hj⟩ => by
        obtain ⟨i, hi⟩ := c.exists_liftedDerivedRoot_of_weight_ne_zero j hj
        refine ⟨i, Subtype.ext (c.unique_index _ _ (c.weight_ne_zero_liftedDerivedRootIndex i) ?_)⟩
        rw [c.weight_liftedDerivedRootIndex, hi]⟩

@[simp]
theorem liftedDerivedRootEquiv_apply_val (i : (J).root) :
    (c.liftedDerivedRootEquiv i).1 = c.liftedDerivedRootIndex i := rfl

theorem fixedAutomorphismEigenvalue_liftedDerivedRootIndex (A : L ≃ₗ⁅ℂ⁆ L)
    (hR : CartanRootDecomposition H) (hA : ∀ x : H, A (x : L) = (x : L))
    (d : CartanWeightBasis (J) κ) (hD : CartanRootDecomposition (J)) (i : (J).root) :
    c.fixedAutomorphismEigenvalue A (c.liftedDerivedRootIndex i) =
      d.automorphismRootScalar (derivedAutomorphism A) i := by
  obtain ⟨v, hv, hne⟩ := i.1.exists_ne_zero
  have hv' := mem_weightSpace_liftedDerivedRoot i hv
  rw [← c.weight_liftedDerivedRootIndex i] at hv'
  have ha := c.apply_weightSpace_of_fixes A hR hA (c.weight_ne_zero_liftedDerivedRootIndex i) hv'
  have hd := d.apply_rootSpace_of_fixes (derivedAutomorphism A) hD
    (fun x => Subtype.ext (hA (derivedCartanInclusion H x))) i hv
  have hd' := congrArg (fun w : D => (w : L)) hd
  exact smul_left_injective ℂ (show (v : L) ≠ 0 from fun h => hne (Subtype.ext h))
    (ha.symm.trans hd')

end CartanWeightBasis

end Langlands.Algebra.HarishChandra
