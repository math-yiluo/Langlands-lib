import Langlands.Stabilization.Elliptic.DualModel.DualRoots
import Langlands.Ngo.Endoscopy.NormalizerProof

/-! # The dual torus in the matrix dual group: diagonal form, Weyl group, centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData SemidirectProduct

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic.DualModelConstruction

variable (D : BasedDatum.{0,0,0}) {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
  (φ : Q →* basedAutomorphisms D.datum D.base)

/-- The weights of the induced representation on the dual torus. -/
def torusWeight (i : Fin (bigN D (Q := Q))) : D.Y :=
  ((φ ((idxEquiv D).symm i).1)⁻¹ : basedAutomorphisms D.datum D.base).val.coweightEquiv
    ((cdata D).wt ((idxEquiv D).symm i).2)

theorem rep_dualSection_val (κ : DualTorus D) :
    (rep D φ (dualSection D κ) : Matrix _ _ ℂ) =
      Matrix.diagonal fun i => (κ (Multiplicative.ofAdd (torusWeight D φ i)) : ℂ) := by
  ext a b
  obtain ⟨⟨q, c⟩, rfl⟩ := (idxEquiv D).surjective a
  obtain ⟨⟨q', d⟩, rfl⟩ := (idxEquiv D).surjective b
  rw [rep_apply, dualPointAction_section, mat_dualSection]
  by_cases hq : q = q'
  · subst hq
    simp only [ite_true, Matrix.diagonal_apply, (idxEquiv D).injective.eq_iff]
    rw [(cdata D).coe_torusHom, Matrix.diagonal_apply]
    by_cases hcd : c = d
    · subst hcd
      simp [torusWeight]
      rfl
    · have : (⟨q, c⟩ : Idx D (Q := Q)) ≠ ⟨q, d⟩ := fun h => hcd (by cases h; rfl)
      simp [hcd, this]
  · have : (⟨q, c⟩ : Idx D (Q := Q)) ≠ ⟨q', d⟩ := fun h => hq (congrArg Sigma.fst h)
    simp [hq, (idxEquiv D).injective.eq_iff, this]

/-- A point of the dual group whose conjugation acts on the dual torus by a lattice
automorphism lies in the extended normalizer. -/
theorem mem_extendedNormalizer {h : DualPoints D} {f : D.Y ≃ₗ[ℤ] D.Y}
    (hf : ∀ z, h * dualSection D z * h⁻¹ = dualSection D (z.comp f.toAddMonoidHom.toMultiplicative)) :
    (inl h : ExtendedDual D) ∈ extendedNormalizer D := by
  rw [extendedNormalizer, Subgroup.mem_normalizer_iff]
  intro n
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t.comp f.toAddMonoidHom.toMultiplicative, ?_⟩
    simp only [extendedSection, MonoidHom.coe_comp, Function.comp_apply]
    rw [← hf, map_mul, map_mul, map_inv]
  · rintro ⟨t, ht⟩
    refine ⟨t.comp f.symm.toAddMonoidHom.toMultiplicative, ?_⟩
    have h1 := hf (t.comp f.symm.toAddMonoidHom.toMultiplicative)
    have h2 : (t.comp f.symm.toAddMonoidHom.toMultiplicative).comp
        f.toAddMonoidHom.toMultiplicative = t := by
      ext y
      simp
    rw [h2] at h1
    have h3 : n = (inl h)⁻¹ * (inl h * n * (inl h)⁻¹) * inl h := by group
    rw [h3, ← ht]
    simp only [extendedSection, MonoidHom.coe_comp, Function.comp_apply]
    rw [← h1, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    group

/-- Conjugation in the matrix dual group realizes exactly the Weyl group on the dual torus. -/
theorem exists_conj_iff_weyl (f : D.Y ≃ₗ[ℤ] D.Y) :
    (∃ x ∈ (rep D φ).range, ∀ z : DualTorus D, x * rep D φ (dualSection D z) * x⁻¹ =
      rep D φ (dualSection D (z.comp f.toAddMonoidHom.toMultiplicative))) ↔
      ∃ w ∈ D.datum.weylGroup, ∀ y, w.coweightEquiv y = f y := by
  obtain ⟨q, hq⟩ := dualNormalizer D
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, hx⟩
    have hf : ∀ z, h * dualSection D z * h⁻¹ =
        dualSection D (z.comp f.toAddMonoidHom.toMultiplicative) := by
      intro z
      apply rep_injective D φ
      rw [map_mul, map_mul, map_inv, hx]
    let n : extendedNormalizer D := ⟨inl h, mem_extendedNormalizer D hf⟩
    have hr : (q n).right = 1 := by rw [hq.2.2.1 n]; rfl
    refine ⟨(q n).left.val, (q n).left.2, fun y => ?_⟩
    have hz : ∀ z : DualTorus D, z (Multiplicative.ofAdd ((q n).left.val.coweightEquiv y)) =
        z (Multiplicative.ofAdd (f y)) := by
      intro z
      have h1 := hq.2.2.2 n z
      have h2 : dualAction D (extendedAut D (q n)) z = z.comp f.toAddMonoidHom.toMultiplicative := by
        apply extendedSection_injective D
        rw [← h1]
        change inl h * extendedSection D z * (inl h)⁻¹ = _
        simp only [extendedSection, MonoidHom.coe_comp, Function.comp_apply]
        rw [← map_inv, ← map_mul, ← map_mul, hf]
      have h3 := congrArg (fun κ : DualTorus D => κ (Multiplicative.ofAdd y)) h2
      simp only [dualAction_apply, extendedAut_apply, hr, OneMemClass.coe_one, mul_one] at h3
      exact h3
    rw [← sub_eq_zero]
    apply eq_zero_of_forall_dualTorus D
    intro z
    rw [ofAdd_sub, map_div, hz, div_self']
  · rintro ⟨w, hw, hwf⟩
    obtain ⟨n, hn⟩ := hq.1 (inl ⟨w, hw⟩)
    have hleft : n.val = inl n.val.left := by
      refine SemidirectProduct.ext rfl ?_
      rw [← hq.2.2.1, hn, right_inl, right_inl]
    refine ⟨rep D φ n.val.left, ⟨_, rfl⟩, fun z => ?_⟩
    have h1 := hq.2.2.2 n z
    rw [hn, hleft] at h1
    have h2 : dualAction D (extendedAut D (inl ⟨w, hw⟩)) z =
        z.comp f.toAddMonoidHom.toMultiplicative := by
      refine MonoidHom.ext fun y => ?_
      have hext : extendedAut D (inl ⟨w, hw⟩) = w := by
        rw [extendedAut_apply, left_inl, right_inl]
        simp
      rw [hext]
      change z (Multiplicative.ofAdd (w.coweightMap (Multiplicative.toAdd y))) =
        z (Multiplicative.ofAdd (f (Multiplicative.toAdd y)))
      rw [← hwf]
      rfl
    rw [h2] at h1
    simp only [extendedSection, MonoidHom.coe_comp, Function.comp_apply] at h1
    rw [← map_inv, ← map_mul, ← map_mul] at h1
    rw [← map_mul, ← map_inv, ← map_mul]
    exact congrArg (rep D φ) (inl_injective h1)

/-- The dual torus is its own centralizer in the matrix dual group. -/
theorem rep_range_inf_centralizer :
    (rep D φ).range ⊓ Subgroup.centralizer
        (((rep D φ).comp (dualSection D)).range : Set (GL (Fin (bigN D (Q := Q))) ℂ)) =
      ((rep D φ).comp (dualSection D)).range := by
  apply le_antisymm
  · rintro x ⟨⟨h, rfl⟩, hc⟩
    have hf : ∀ z, h * dualSection D z * h⁻¹ =
        dualSection D (z.comp (LinearEquiv.refl ℤ D.Y).toAddMonoidHom.toMultiplicative) := by
      intro z
      apply rep_injective D φ
      have hz := hc (rep D φ (dualSection D z)) ⟨z, rfl⟩
      rw [map_mul, map_mul, map_inv, ← hz, mul_inv_cancel_right]
      rfl
    obtain ⟨q, hq⟩ := dualNormalizer D
    let n : extendedNormalizer D := ⟨inl h, mem_extendedNormalizer D hf⟩
    have hr : (q n).right = 1 := by rw [hq.2.2.1 n]; rfl
    have hact : ∀ z, dualAction D (extendedAut D (q n)) z = dualAction D 1 z := by
      intro z
      rw [map_one]
      apply extendedSection_injective D
      rw [← hq.2.2.2 n z]
      change inl h * extendedSection D z * (inl h)⁻¹ = _
      simp only [extendedSection, MonoidHom.coe_comp, Function.comp_apply]
      rw [← map_inv, ← map_mul, ← map_mul, hf]
      rfl
    have h1 : extendedAut D (q n) = 1 := DualNormalizer.action_faithful D hact
    have hl : (q n).left = 1 := by
      rw [extendedAut_apply, hr] at h1
      apply Subtype.ext
      simpa using h1
    have hq1 : q n = 1 := SemidirectProduct.ext hl hr
    obtain ⟨t, ht⟩ := (hq.2.1 n).mp hq1
    refine ⟨t, ?_⟩
    have := congrArg SemidirectProduct.left ht
    simp only [extendedSection, MonoidHom.coe_comp, Function.comp_apply, left_inl] at this
    change rep D φ (dualSection D t) = rep D φ h
    rw [this]
    rfl
  · rintro _ ⟨z, rfl⟩
    refine ⟨⟨dualSection D z, rfl⟩, ?_⟩
    rintro _ ⟨z', rfl⟩
    simp only [MonoidHom.coe_comp, Function.comp_apply]
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm z' z]

end Langlands.Stabilization.Elliptic.DualModelConstruction
