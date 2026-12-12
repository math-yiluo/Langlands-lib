import Langlands.Algebra.ReductiveAdjointRank

noncomputable section

open LieAlgebra LieModule

namespace Langlands.Algebra.HarishChandra

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

local notation "D" => derivedSeries k L 1
local notation "Z" => center k L

/-- The intersection of a Cartan with the derived ideal, viewed in that ideal. -/
abbrev derivedCartan (H : LieSubalgebra k L) : LieSubalgebra k (D) :=
  H.comap (D).incl

variable (H : LieSubalgebra k L)

local notation "J" => derivedCartan H

/-- The inclusion of the derived Cartan into the full Cartan. -/
def derivedCartanInclusion : (J) →ₗ⁅k⁆ H where
  toFun x := ⟨((x : D) : L), x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private theorem derivedCartanInclusion_injective :
    Function.Injective (derivedCartanInclusion H) := fun _ _ h =>
  Subtype.ext (Subtype.ext (congrArg (fun z : H => (z : L)) h))

theorem mem_derived_weightSpace_of_mem_weightSpace {α : H → k} {v : D}
    (hv : (v : L) ∈ weightSpace L α) :
    v ∈ weightSpace (D) (α ∘ derivedCartanInclusion H) := by
  refine (mem_weightSpace _ _).mpr fun x => Subtype.ext ?_
  exact (mem_weightSpace _ _).mp hv (derivedCartanInclusion H x)

theorem mem_derived_of_mem_nonzero_weightSpace {α : H → k} (hα : α ≠ 0)
    {v : L} (hv : v ∈ weightSpace L α) : v ∈ (D) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hα
  have hw : ⁅(x : L), v⁆ ∈ (D : LieSubalgebra k L).toSubmodule := by
    rw [coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨x, v, rfl⟩
  have he : ⁅(x : L), v⁆ = α x • v := (mem_weightSpace _ _).mp hv x
  rw [he] at hw
  have hs := (D).smul_mem (α x)⁻¹ hw
  rwa [smul_smul, inv_mul_cancel₀ hx, one_smul] at hs

variable [hH : H.IsCartanSubalgebra]

private theorem center_le_cartan : (Z).toLieSubalgebra ≤ H := by
  intro z hz
  rw [← hH.self_normalizing, H.mem_normalizer_iff']
  exact fun y _ => hz y ▸ H.zero_mem

variable [FiniteDimensional k L] [IsKilling k (L ⧸ center k L)]

private theorem sub_derivedPart_mem_center (x : L) :
    x - ((derivedPart (K := k) x : D) : L) ∈ (Z) := by
  obtain ⟨⟨z, d⟩, rfl⟩ := (centerProdDerivedEquiv (K := k)).surjective x
  change centerProdDerivedEquiv (z, d) - ((derivedPart (K := k)
    (centerProdDerivedEquiv (z, d)) : D) : L) ∈ (Z)
  rw [derivedPart_centerProdDerivedEquiv, centerProdDerivedEquiv_apply, add_sub_cancel_right]
  exact z.property

private theorem derivedPart_mem_derivedCartan (x : H) :
    derivedPart (K := k) (x : L) ∈ (J) := by
  change ((derivedPart (K := k) (x : L) : D) : L) ∈ H
  have hz := center_le_cartan H (sub_derivedPart_mem_center (x : L))
  simpa only [sub_sub_cancel] using H.sub_mem x.property hz

/-- Project the full Cartan onto its derived summand along the center. -/
def derivedCartanProjection : H →ₗ⁅k⁆ (J) where
  toFun x := ⟨derivedPart (K := k) (x : L), derivedPart_mem_derivedCartan H x⟩
  map_add' x y := Subtype.ext (map_add (derivedPart (K := k)) (x : L) (y : L))
  map_smul' a x := Subtype.ext (map_smul (derivedPart (K := k)) a (x : L))
  map_lie' := fun {x y} => Subtype.ext ((derivedPart (K := k)).map_lie (x : L) (y : L))

@[simp]
theorem derivedCartanProjection_inclusion (x : J) :
    derivedCartanProjection H (derivedCartanInclusion H x) = x :=
  Subtype.ext (derivedPart_coe (x : D))

theorem derivedCartanProjection_surjective : Function.Surjective (derivedCartanProjection H) :=
  fun x => ⟨derivedCartanInclusion H x, derivedCartanProjection_inclusion H x⟩

private theorem lie_eq_derivedCartanProjection (x : H) (v : D) :
    ⁅(x : L), (v : L)⁆ = ((⁅(derivedCartanProjection H x : D), v⁆ : D) : L) := by
  have h := LinearMap.congr_fun (ad_eq_comp_derivedPart (K := k) (x : L)) (v : L)
  change ⁅(x : L), (v : L)⁆ =
    ((⁅derivedPart (K := k) (x : L), derivedPart (K := k) (v : L)⁆ : D) : L) at h
  rw [derivedPart_coe] at h
  exact h

/-- The derived intersection is a Cartan of the derived ideal. -/
theorem derivedCartan_isCartan : (J).IsCartanSubalgebra := by
  refine ⟨(derivedCartanInclusion_injective H).lieAlgebra_isNilpotent, ?_⟩
  refine le_antisymm ?_ (J).le_normalizer
  intro v hv
  change (v : L) ∈ H
  rw [← hH.self_normalizing, H.mem_normalizer_iff']
  intro x hx
  have he := lie_eq_derivedCartanProjection H ⟨x, hx⟩ v
  change ⁅x, (v : L)⁆ = _ at he
  rw [he]
  exact ((J).mem_normalizer_iff' v).mp hv _ (derivedCartanProjection H ⟨x, hx⟩).property

/-- A weight space in the derived ideal is a full Cartan weight space
    along the derived projection. -/
theorem mem_weightSpace_of_mem_derived_weightSpace {β : J → k} {v : D}
    (hv : v ∈ weightSpace (D) β) :
    (v : L) ∈ weightSpace L (β ∘ derivedCartanProjection H) := by
  refine (mem_weightSpace _ _).mpr fun x => ?_
  change ⁅(x : L), (v : L)⁆ = β (derivedCartanProjection H x) • (v : L)
  rw [lie_eq_derivedCartanProjection]
  exact congrArg (fun z : D => (z : L))
    ((mem_weightSpace _ _).mp hv (derivedCartanProjection H x))

theorem weight_comp_derivedCartanInclusion_projection {α : H → k} {v : D}
    (hv : (v : L) ∈ weightSpace L α) (hne : v ≠ 0) :
    (α ∘ derivedCartanInclusion H) ∘ derivedCartanProjection H = α := by
  have hmem := mem_weightSpace_of_mem_derived_weightSpace H
    (mem_derived_weightSpace_of_mem_weightSpace H hv)
  funext x
  exact smul_left_injective k (show (v : L) ≠ 0 from fun h => hne (Subtype.ext h))
    (((mem_weightSpace _ _).mp hmem x).symm.trans ((mem_weightSpace _ _).mp hv x))

variable {H}

omit [FiniteDimensional k L] [IsKilling k (L ⧸ center k L)] in
private theorem automorphism_mem_derived (A : L ≃ₗ⁅k⁆ L) {x : L} (hx : x ∈ (D)) :
    A x ∈ (D) := by
  rw [← LieIdeal.derivedSeries_map_eq 1 (f := A.toLieHom) A.surjective]
  exact LieIdeal.mem_map (f := A.toLieHom) hx

/-- Restriction of an automorphism to the characteristic derived ideal. -/
def derivedAutomorphism (A : L ≃ₗ⁅k⁆ L) : (D) ≃ₗ⁅k⁆ (D) where
  toFun x := ⟨A x, automorphism_mem_derived A x.property⟩
  invFun x := ⟨A.symm x, automorphism_mem_derived A.symm x.property⟩
  left_inv x := Subtype.ext (A.symm_apply_apply (x : L))
  right_inv x := Subtype.ext (A.apply_symm_apply (x : L))
  map_add' x y := Subtype.ext (A.map_add (x : L) (y : L))
  map_smul' a x := Subtype.ext (A.map_smul a (x : L))
  map_lie' := fun {x y} => Subtype.ext (A.map_lie (x : L) (y : L))

omit [FiniteDimensional k L] [IsKilling k (L ⧸ center k L)] in
@[simp]
theorem coe_derivedAutomorphism_apply (A : L ≃ₗ⁅k⁆ L) (x : D) :
    ((derivedAutomorphism A x : D) : L) = A (x : L) := rfl

end Langlands.Algebra.HarishChandra
