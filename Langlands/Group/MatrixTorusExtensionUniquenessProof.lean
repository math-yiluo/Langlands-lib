import Langlands.Group.MatrixTorusExtension.AlgebraicGraph
import Langlands.Group.MatrixTorusExtensionProof
import Langlands.Group.MatrixTorusExtensionUniquenessStatement

/-! # Conjugacy of extensions with the same torus restriction -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Weighted.LatticeExponential (Dual)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Group.MatrixTorusExtension

variable {n n₁ : ℕ} {Y Y₁ : Type} [AddCommGroup Y] [AddCommGroup Y₁]
  {H : Subgroup (ComplexGL n)} {j : Dual Y →* ComplexGL n}
  {H₁ : Subgroup (ComplexGL n₁)} {j₁ : Dual Y₁ →* ComplexGL n₁}
  {f : Y₁ →ₗ[ℤ] Y} {A : Model H j} {B : Model H₁ j₁}

/-- Any homomorphism into the target with the prescribed torus restriction
is conjugate to the matrix homomorphism of the cover. -/
theorem Cover.conjugate_matrix (P : Cover A B f) (i : H →* ComplexGL n₁)
    (hi : i.range ≤ H₁)
    (ht : ∀ z (hz : j z ∈ H), i ⟨_,hz⟩ = j₁ (z.comp f.toAddMonoidHom.toMultiplicative)) :
    ∃ u ∈ H₁, ∀ x, i x = u * P.matrix x * u⁻¹ := by
  let i' := i.codRestrict H₁ (fun x => hi ⟨x,rfl⟩)
  let m := B.equiv.symm.toMonoidHom.comp (i'.comp A.equiv.toMonoidHom)
  have hm (x) : B.ρ.rationalMatrix (m x) = i (A.equiv x) := B.matrix_symm (i' (A.equiv x))
  have htor (z) : m (rationalPoints.map A.i (A.e z)) =
      rationalPoints.map P.emb (rationalPoints.map A.i (A.e z)) := by
    let x := A.equiv (rationalPoints.map A.i (A.e z))
    have hx : x.val = j z := A.he z
    have hz : j z ∈ H := hx ▸ x.property
    have he : A.equiv (rationalPoints.map A.i (A.e z)) = ⟨_,hz⟩ := Subtype.ext hx
    apply B.ρ.rationalMatrix_injective
    rw [hm,he,ht,P.points,B.he]
  obtain ⟨a,ha⟩ := algebraic_of_torus A.hG B.hG A.i A.hi A.hS (A.i ≫ P.emb) m (by
    intro t
    obtain ⟨z,rfl⟩ := A.e.surjective t
    rw [map_comp,htor])
  obtain ⟨u,hu⟩ := P.unique a (by intro z; rw [ha,htor])
  refine ⟨B.ρ.rationalMatrix (rationalPoints.map P.emb u),B.hrange.le ⟨_,rfl⟩,fun x => ?_⟩
  rw [← A.equiv.apply_symm_apply x,← hm,← ha,hu,P.matrix_eq,A.equiv.symm_apply_apply,
    map_mul,map_mul,map_inv,map_mul,map_mul,map_inv]

/-- Two continuous injective extensions of the prescribed torus inclusion
are conjugate by a single element of the target group. -/
theorem uniqueness : UniquenessStatement := by
  intro n n₁ Y Y₁ _ _ _ _ _ _ H H₁ j j₁ hj hj₁ f hf hr hn i k _ _ hi _ _ hk hit hkt
  obtain ⟨A⟩ := hj.model
  obtain ⟨B⟩ := hj₁.model
  obtain ⟨P⟩ := A.cover B hj hf hr hn
  obtain ⟨u,hu,hiu⟩ := P.conjugate_matrix i hi hit
  obtain ⟨v,hv,hkv⟩ := P.conjugate_matrix k hk hkt
  refine ⟨u * v⁻¹,H₁.mul_mem hu (H₁.inv_mem hv),fun x => ?_⟩
  rw [hiu,hkv]
  group

end Langlands.Group.MatrixTorusExtension
