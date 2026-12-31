import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Mathlib.Analysis.Convex.Segment
import Mathlib.GroupTheory.Index

/-! # Relative indices of Lie lattices on a segment -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

private theorem index_factor {G : Type*} [AddCommGroup G] (L M N : AddSubgroup G)
    (h : N ⊓ L ≤ M) (h' : M ≤ (M ⊓ L) ⊔ N) :
    N.relIndex M * M.relIndex L = N.relIndex L := by
  have he : (M ⊓ L) ⊔ N = M ⊔ N :=
    le_antisymm (sup_le_sup_right inf_le_left _) (sup_le h' le_sup_right)
  have hf : (N ⊓ M) ⊓ L = N ⊓ L := by
    rw [inf_right_comm, inf_eq_left.mpr h]
  calc
    _ = N.relIndex (M ⊓ L) * M.relIndex L := by
      rw [← AddSubgroup.relIndex_sup_right M N, ← AddSubgroup.relIndex_sup_right (M ⊓ L) N, he]
    _ = _ := by
      rw [AddSubgroup.relIndex_inf_mul_relIndex, ← AddSubgroup.inf_relIndex_right (N ⊓ M) L,
        hf, AddSubgroup.inf_relIndex_right]

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {p v q : ToralPoint D ℚ}

private theorem between (hv : v ∈ segment ℚ p q) (χ : D.X) (h : p χ ≤ q χ) :
    p χ ≤ v χ ∧ v χ ≤ q χ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  constructor
  · nlinarith [mul_nonneg hb (sub_nonneg.mpr h), congrArg (· * p χ) hab]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr h), congrArg (· * q χ) hab]

namespace Chart.Coordinates

/-- Along a segment, the intersection of the two endpoint lattices lies
in every intermediate lattice, at any fixed depth. -/
theorem lattice_inf_le_of_segment (f : C.Coordinates) (d : ℚ) (hv : v ∈ segment ℚ p q) :
    f.lattice q d ⊓ f.lattice p d ≤ f.lattice v d := by
  rintro X ⟨hXq, hXp⟩
  change X ∈ f.lattice q d at hXq
  change X ∈ f.lattice p d at hXp
  rw [f.mem_lattice] at hXq hXp ⊢
  refine ⟨hXp.1, fun a => ?_⟩
  rcases le_total (p (D.datum.root a)) (q (D.datum.root a)) with ha | ha
  · exact (WithTop.coe_le_coe.mpr (sub_le_sub_left (between hv _ ha).1 d)).trans (hXp.2 a)
  · rw [segment_symm] at hv
    exact (WithTop.coe_le_coe.mpr (sub_le_sub_left (between hv _ ha).1 d)).trans (hXq.2 a)

/-- If an invariant integral cocharacter has the prescribed positive roots,
the directed lattice index factors through any point of the segment. -/
theorem lattice_relIndex_segment_of_direction (f : C.Coordinates) (d : ℚ) (hc : C.Realizes t)
    (hv : v ∈ segment ℚ p q) {w : D.X →ₗ[ℤ] ℤ}
    (hw : ∀ τ χ, w (t.weight τ χ) = w χ)
    (hs : ∀ a : R, 0 < w (D.datum.root a) ↔ p (D.datum.root a) < q (D.datum.root a)) :
    (f.lattice q d).relIndex (f.lattice v d) * (f.lattice v d).relIndex (f.lattice p d) =
      (f.lattice q d).relIndex (f.lattice p d) := by
  apply index_factor _ _ _ (f.lattice_inf_le_of_segment d hv)
  obtain ⟨ν, hν⟩ := hc.exists_inApartment w hw
  have : IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom :=
    (Dynamic.Affine.isClosedSubgroup_unipotentHom ν).isAffineHom
  intro X hX
  obtain ⟨Y, hY⟩ := f.exists_radical_projection hν X
  obtain ⟨hT, hZ⟩ := f.support_of_mem_radicalLie hν Y.property
  have hYv : Y.val ∈ f.lattice v d := by
    rw [f.mem_lattice] at hX ⊢
    refine ⟨by simp [hT], fun a => ?_⟩
    rcases lt_or_ge 0 (w (D.datum.root a)) with ha | ha
    · rw [hY a ha]
      exact hX.2 a
    · simp [hZ a ha]
  have hZ' : X - Y.val ∈ f.lattice p d := by
    rw [f.mem_lattice] at hX ⊢
    simp only [map_sub, Prod.fst_sub, Prod.snd_sub, hT, sub_zero, Pi.sub_apply]
    refine ⟨hX.1, fun a => ?_⟩
    rcases lt_or_ge 0 (w (D.datum.root a)) with ha | ha
    · simp [hY a ha]
    · have hle := le_of_not_gt (mt (hs a).mpr ha.not_gt)
      have hv' : v ∈ segment ℚ q p := by rwa [segment_symm]
      rw [hZ a ha, sub_zero]
      exact (WithTop.coe_le_coe.mpr (sub_le_sub_left (between hv' _ hle).2 d)).trans (hX.2 a)
  have hYq : Y.val ∈ f.lattice q d := by
    rw [f.mem_lattice] at hYv ⊢
    refine ⟨hYv.1, fun a => ?_⟩
    rcases lt_or_ge 0 (w (D.datum.root a)) with ha | ha
    · exact (WithTop.coe_le_coe.mpr
        (sub_le_sub_left (between hv _ ((hs a).mp ha).le).2 d)).trans (hYv.2 a)
    · simp [hZ a ha]
  exact AddSubgroup.mem_sup.mpr
    ⟨X - Y.val, ⟨(f.lattice v d).sub_mem hX hYv, hZ'⟩, Y.val, hYq, sub_add_cancel _ _⟩

end Chart.Coordinates
end Langlands.Endoscopy.Weighted.Facet
