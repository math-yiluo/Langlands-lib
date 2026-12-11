import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingSupports
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.DeterminantSplitting

/-! # The projection onto the strictly upper blocks

A determinant of an endomorphism restricted to an invariant subspace `A` of a vector space
`V = A ⊕ B` equals the determinant on all of `V` of the endomorphism extended by the identity,
or composed with the projection onto `A`. For a similitude model over a commutative ring, the
entrywise projection `ringUpperProj P` onto the strictly upper blocks commutes with every
linear map preserving the strictly upper blocks and their complement, in particular with
conjugation by block-diagonal matrices. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe u v r

/-- A linear map preserving two complementary subspaces commutes with a projection onto the
first along the second. -/
theorem comp_proj_eq_proj_comp {R : Type*} [Semiring R] {V : Type*} [AddCommMonoid V]
    [Module R V] {A B : Submodule R V} (hAB : Codisjoint A B)
    (π f : V →ₗ[R] V) (hπA : ∀ x ∈ A, π x = x) (hπB : ∀ x ∈ B, π x = 0)
    (hfA : ∀ x ∈ A, f x ∈ A) (hfB : ∀ x ∈ B, f x ∈ B) (x : V) : f (π x) = π (f x) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hAB.eq_top ▸ Submodule.mem_top (x := x))
  rw [map_add π, hπA a ha, hπB b hb, add_zero, map_add f, map_add π, hπA _ (hfA a ha),
    hπB _ (hfB b hb), add_zero]

section Projection

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- An endomorphism preserving a complemented subspace `A` and fixing a complement `B`
pointwise has the determinant of its restriction to `A`. -/
theorem det_eq_det_restrict_of_eq_self [FiniteDimensional k V] {A B : Submodule k V}
    (hAB : IsCompl A B) (f : V →ₗ[k] V) (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ x ∈ B, f x = x) :
    LinearMap.det f = LinearMap.det (f.restrict hA) := by
  have hB' : ∀ x ∈ B, f x ∈ B := fun x hx => (hB x hx).symm ▸ hx
  have hAB' : ∀ x ∈ A ⊔ B, f x ∈ A ⊔ B := by
    rw [hAB.sup_eq_top]
    exact fun _ _ => Submodule.mem_top
  have htop : ∀ x ∈ (⊤ : Submodule k V), f x ∈ (⊤ : Submodule k V) :=
    fun _ _ => Submodule.mem_top
  have hid : f.restrict hB' = LinearMap.id := by
    ext x
    exact hB x.val x.property
  rw [← det_restrict_top f htop, det_restrict_congr f hAB.sup_eq_top.symm htop hAB',
    det_restrict_sup f hAB.disjoint hA hB' hAB', hid, LinearMap.det_id, mul_one]

/-- With `π` a projection onto `A` along `B`, the determinant of `f ∘ π + (1 - π)` is the
determinant of `f` on `A`. -/
theorem det_comp_proj_add_eq [FiniteDimensional k V] {A B : Submodule k V} (hAB : IsCompl A B)
    (π f : V →ₗ[k] V) (hπA : ∀ x ∈ A, π x = x) (hπB : ∀ x ∈ B, π x = 0)
    (hfA : ∀ x ∈ A, f x ∈ A) :
    LinearMap.det (f ∘ₗ π + (LinearMap.id - π)) = LinearMap.det (f.restrict hfA) := by
  have hA : ∀ x ∈ A, (f ∘ₗ π + (LinearMap.id - π) : V →ₗ[k] V) x ∈ A := by
    intro x hx
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hπA x hx, sub_self, add_zero]
    exact hfA x hx
  rw [det_eq_det_restrict_of_eq_self hAB _ hA fun x hx => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hπB x hx, map_zero, sub_zero, zero_add]]
  congr 1
  ext x
  simp only [LinearMap.coe_restrict_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.id_apply, hπA x.val x.property, sub_self, add_zero]

/-- With `π` a projection onto `A` along `B`, the determinant of `1 - f ∘ π` is the
determinant of `1 - f` on `A`. -/
theorem det_id_sub_comp_proj_eq [FiniteDimensional k V] {A B : Submodule k V}
    (hAB : IsCompl A B) (π f : V →ₗ[k] V) (hπA : ∀ x ∈ A, π x = x) (hπB : ∀ x ∈ B, π x = 0)
    (hfA : ∀ x ∈ A, f x ∈ A) (hfA' : ∀ x ∈ A, (LinearMap.id - f : V →ₗ[k] V) x ∈ A) :
    LinearMap.det (LinearMap.id - f ∘ₗ π) = LinearMap.det ((LinearMap.id - f).restrict hfA') := by
  have hA : ∀ x ∈ A, (LinearMap.id - f ∘ₗ π : V →ₗ[k] V) x ∈ A := by
    intro x hx
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, hπA x hx]
    exact sub_mem hx (hfA x hx)
  rw [det_eq_det_restrict_of_eq_self hAB _ hA fun x hx => by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, hπB x hx,
      map_zero, sub_zero]]
  congr 1
  ext x
  simp only [LinearMap.coe_restrict_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply, hπA x.val x.property]

end Projection

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

open Classical in
/-- The entrywise projection onto the positions satisfying `Q`. -/
def ringSupportProj (Q : C.unitary.W → Fin n → Fin n → Prop) : C.unitary.R →ₗ[S] C.unitary.R where
  toFun X w i j := if Q w i j then X w i j else 0
  map_add' X Y := by
    funext w i j
    change (if Q w i j then X w i j + Y w i j else 0) =
      (if Q w i j then X w i j else 0) + (if Q w i j then Y w i j else 0)
    split_ifs <;> simp
  map_smul' s X := by
    funext w i j
    have h := C.ring_smul_entry s (fun w i j => if Q w i j then X w i j else 0 : C.unitary.R) w i j
    rw [RingHom.id_apply, C.ring_smul_entry]
    refine Eq.trans ?_ h.symm
    split_ifs <;> simp_all

open Classical in
theorem ringSupportProj_apply (Q : C.unitary.W → Fin n → Fin n → Prop) (X : C.unitary.R)
    (w : C.unitary.W) (i j : Fin n) :
    C.ringSupportProj Q X w i j = if Q w i j then X w i j else 0 := rfl

theorem ringSupportProj_mem (Q : C.unitary.W → Fin n → Fin n → Prop) (X : C.unitary.R) :
    C.ringSupportProj Q X ∈ C.ringSupportSubmodule Q := by
  intro w i j h
  classical
  rw [ringSupportProj_apply, ite_eq_right h]

theorem ringSupportProj_of_mem {Q : C.unitary.W → Fin n → Fin n → Prop} {X : C.unitary.R}
    (hX : X ∈ C.ringSupportSubmodule Q) : C.ringSupportProj Q X = X := by
  classical
  funext w i j
  rw [ringSupportProj_apply]
  by_cases h : Q w i j
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, hX w i j h]

theorem ringSupportProj_of_mem_compl {Q : C.unitary.W → Fin n → Fin n → Prop} {X : C.unitary.R}
    (hX : X ∈ C.ringSupportSubmodule fun w i j => ¬ Q w i j) : C.ringSupportProj Q X = 0 := by
  classical
  funext w i j
  rw [ringSupportProj_apply]
  by_cases h : Q w i j
  · rw [ite_eq_left h, hX w i j (not_not.mpr h)]
    rfl
  · rw [ite_eq_right h]
    rfl

theorem isCompl_ringSupportSubmodule (Q : C.unitary.W → Fin n → Fin n → Prop) :
    IsCompl (C.ringSupportSubmodule Q) (C.ringSupportSubmodule fun w i j => ¬ Q w i j) := by
  refine ⟨C.disjoint_ringSupportSubmodule fun w i j h h' => h' h, ?_⟩
  rw [codisjoint_iff, C.ringSupportSubmodule_sup]
  refine top_le_iff.mp ?_
  rw [← C.ringSupportSubmodule_true]
  exact C.ringSupportSubmodule_mono fun w i j _ => em _

variable (P : StandardLeviShape C.unitary)

/-- The positions in the strictly upper blocks. -/
abbrev upperPositions : C.unitary.W → Fin n → Fin n → Prop :=
  fun w i j => (P.blockOf w i : ℕ) + 0 + 1 ≤ P.blockOf w j

/-- The entrywise projection onto the strictly upper blocks. -/
abbrev ringUpperProj : C.unitary.R →ₗ[S] C.unitary.R := C.ringSupportProj (C.upperPositions P)

/-- The matrices supported off the strictly upper blocks. -/
abbrev ringNonUpperBlocks : Submodule S C.unitary.R :=
  C.ringSupportSubmodule fun w i j => ¬ C.upperPositions P w i j

theorem isCompl_ringUpperBlocks : IsCompl (C.ringUpperBlocks P 0) (C.ringNonUpperBlocks P) :=
  C.isCompl_ringSupportSubmodule _

theorem ringConjLinear_mem_ringNonUpperBlocks {g : C.H} (hg : g.val ∈ C.ringDiagBlocks P)
    (hg' : (g⁻¹).val ∈ C.ringDiagBlocks P) {Y : C.unitary.R}
    (hY : Y ∈ C.ringNonUpperBlocks P) : C.ringConjLinear g Y ∈ C.ringNonUpperBlocks P :=
  C.ringConjLinear_mem_ringBlockSupport P (T := fun _ a b => ¬ ((a : ℕ) + 0 + 1 ≤ b)) hg hg' hY

theorem ringConjLinear_ringUpperProj {g : C.H} (hg : g.val ∈ C.ringDiagBlocks P)
    (hg' : (g⁻¹).val ∈ C.ringDiagBlocks P) (X : C.unitary.R) :
    C.ringConjLinear g (C.ringUpperProj P X) = C.ringUpperProj P (C.ringConjLinear g X) :=
  comp_proj_eq_proj_comp (C.isCompl_ringUpperBlocks P).codisjoint _ _
    (fun _ hx => C.ringSupportProj_of_mem hx) (fun _ hx => C.ringSupportProj_of_mem_compl hx)
    (fun _ hx => C.ringConjLinear_mem_ringBlockSupport P hg hg' hx)
    (fun _ hx => C.ringConjLinear_mem_ringNonUpperBlocks P hg hg' hx) X

end SimilitudeModel

end Langlands.BaseChange.Unitary
