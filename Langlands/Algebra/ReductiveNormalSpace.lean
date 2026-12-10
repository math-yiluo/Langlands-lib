import Langlands.Algebra.ReductiveAdjointRank

/-!
# A normal complement with central directions

The inverse image of a derived normal complement under the derived
projection adds the center to the normal variables. It complements
the ambient adjoint range.
-/

noncomputable section

open Function LieAlgebra Module

namespace Langlands.Algebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K (L ⧸ LieAlgebra.center K L)]

local notation "Z" => LieAlgebra.center K L
local notation "D" => LieAlgebra.derivedSeries K L 1
local notation "projD" => derivedPart (K := K) (L := L)

/-- The inverse image of a subspace of the derived ideal by the
projection onto that ideal. -/
def centerAdjoinedNormal (W : Submodule K D) : Submodule K L :=
  W.comap (projD).toLinearMap

theorem range_ad_eq_map_derivedPart (x : L) :
    (LieAlgebra.ad K L x).range =
      (LieAlgebra.ad K D (projD x)).range.map (D).incl.toLinearMap := by
  rw [ad_eq_comp_derivedPart, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (derivedPart_surjective (K := K) (L := L))),
    LinearMap.range_comp]

theorem isCompl_range_ad_centerAdjoinedNormal (x : L) {W : Submodule K D}
    (hW : IsCompl (LieAlgebra.ad K D (projD x)).range W) :
    IsCompl (LieAlgebra.ad K L x).range (centerAdjoinedNormal W) := by
  let R := (LieAlgebra.ad K D (projD x)).range
  rw [range_ad_eq_map_derivedPart]
  change IsCompl (R.map (D).incl.toLinearMap) (centerAdjoinedNormal W)
  constructor
  · rw [Submodule.disjoint_def]
    rintro y ⟨v, hv, rfl⟩ hw
    change projD (v : L) ∈ W at hw
    rw [derivedPart_coe] at hw
    have hzero := (Submodule.disjoint_def.mp hW.disjoint) v hv hw
    rw [hzero, map_zero]
  · rw [codisjoint_iff]
    apply top_unique
    intro y _
    have h : projD y ∈ R ⊔ W := hW.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h
    have hyv : y - (u : L) ∈ centerAdjoinedNormal W := by
      change projD (y - (u : L)) ∈ W
      rw [map_sub, derivedPart_coe, ← huv, add_sub_cancel_left]
      exact hv
    exact Submodule.mem_sup.mpr ⟨u, ⟨u, hu, rfl⟩, y - (u : L), hyv, add_sub_cancel _ _⟩

/-- The normal subspace obtained by adjoining the center has coordinates
given by the product of the center and the original subspace. -/
def centerAdjoinedNormalEquiv (W : Submodule K D) :
    (Z × W) ≃ₗ[K] centerAdjoinedNormal W := by
  let e := centerProdDerivedEquiv (K := K) (L := L)
  let f : (Z × W) →ₗ[K] L :=
    e.toLinearEquiv.toLinearMap.comp (LinearMap.prodMap LinearMap.id W.subtype)
  have hf (p : Z × W) : f p ∈ centerAdjoinedNormal W := by
    change projD (e (p.1, p.2)) ∈ W
    rw [show projD (e (p.1, p.2)) = (p.2 : D) from derivedPart_centerProdDerivedEquiv _ _]
    exact p.2.2
  apply LinearEquiv.ofBijective (f.codRestrict _ hf)
  constructor
  · rintro ⟨z, u⟩ ⟨w, v⟩ heq
    have h := congrArg (fun x : centerAdjoinedNormal W => (x : L)) heq
    change e (z, u) = e (w, v) at h
    have hh := e.injective h
    exact Prod.ext (congrArg (fun p : Z × D => p.1) hh)
      (Subtype.ext (congrArg (fun p : Z × D => p.2) hh))
  · intro y
    obtain ⟨⟨z, v⟩, heq⟩ := e.surjective (y : L)
    have hv : v ∈ W := by
      have h := y.2
      change projD (y : L) ∈ W at h
      change e (z, v) = (y : L) at heq
      rwa [← heq, derivedPart_centerProdDerivedEquiv] at h
    exact ⟨(z, ⟨v, hv⟩), Subtype.ext heq⟩

@[simp]
theorem centerAdjoinedNormalEquiv_apply (W : Submodule K D) (z : Z) (w : W) :
    (centerAdjoinedNormalEquiv W (z, w) : L) =
      (z : L) + ((w : D) : L) := rfl

@[simp]
theorem derivedPart_centerAdjoinedNormalEquiv (W : Submodule K D) (z : Z) (w : W) :
    projD (centerAdjoinedNormalEquiv W (z, w) : L) = (w : D) :=
  derivedPart_centerProdDerivedEquiv z w

end Langlands.Algebra
