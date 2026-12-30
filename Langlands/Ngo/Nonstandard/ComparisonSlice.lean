import Langlands.Ngo.Counting.AffineLangWeil
import Langlands.Ngo.Nonstandard.StableFiber

/-! # Rational parameters on a slice of the comparison base -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace Langlands.Ngo.Nonstandard
open Counting

/-- A geometrically integral affine parameter scheme mapping to the comparison base. -/
structure ComparisonSlice (k : Type u) [Field k] where
  Z : Over (Spec (.of k))
  [lft : LocallyOfFiniteType Z.hom]
  [qc : QuasiCompact Z.hom]
  [sep : IsSeparated Z.hom]
  A : Type u
  [ring : CommRing A]
  [algebra : Algebra k A]
  [ft : Algebra.FiniteType k A]
  [integral : IsDomain (AlgebraicClosure k ⊗[k] A)]
  i : Over.mk (Spec.algebraMap k A) ⟶ Z

namespace ComparisonSlice
attribute [local instance] lft qc sep ring algebra ft integral

variable {k : Type u} [Field k] (S : ComparisonSlice k)

/-- Extend the comparison base to the field of a parameter. -/
abbrev extend (E : Type u) [Field E] [Algebra k E] : Over (Spec (.of E)) :=
  Over.mk (pullback.snd S.Z.hom (Spec.algebraMap k E))

section
variable {E : Type u} [Field E] [Algebra k E]

/-- The point of the extended base induced by an algebra map from the slice. -/
def sectionAt (p : S.A →ₐ[k] E) : (S.extend E).hom.fieldPoints E := by
  let q := Spec.map (CommRingCat.ofHom p.toRingHom) ≫ S.i.left
  have eq : q ≫ S.Z.hom = 𝟙 _ ≫ Spec.algebraMap k E := by
    rw [Category.id_comp]
    unfold q
    rw [Category.assoc, Over.w]
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k S.A)) = Spec.map (CommRingCat.ofHom (algebraMap k E))
    rw [← Spec.map_comp]
    congr 1
    ext a
    simp
  refine ⟨pullback.lift q (𝟙 _) eq, ?_⟩
  change pullback.lift q (𝟙 _) eq ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom (algebraMap E E))
  rw [pullback.lift_snd, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

theorem sectionAt_fst (p : S.A →ₐ[k] E) :
    (S.sectionAt p).1 ≫ pullback.fst S.Z.hom (Spec.algebraMap k E) =
      Spec.map (CommRingCat.ofHom p.toRingHom) ≫ S.i.left :=
  pullback.lift_fst _ _ _

/-- Underlying finite point used for the two stable fibre identifications. -/
def point [Finite E] (p : S.A →ₐ[k] E) : (S.extend E).left.finitePoints :=
  ⟨_, (S.extend E).hom.base_mem_finitePoints_of_fieldPoints E (S.sectionAt p) (IsLocalRing.closedPoint _)⟩

end

/-- The degree cutoff is independent of the finite extension. -/
theorem points_large [Finite k] :
    ∃ n₀ : ℕ, ∀ (E : Type u) [Field E] [Algebra k E] [Finite E],
      n₀ ≤ Module.finrank k E → Nonempty (S.A →ₐ[k] E) := by
  obtain ⟨N, hN⟩ := (affinePointEstimate k S.A (AlgebraicClosure k)).exists_bound
  refine ⟨N, ?_⟩
  intro E _ _ _ le
  apply hN
  rw [Module.natCard_eq_pow_finrank (K := k)]
  exact le.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left Finite.one_lt_card _))

/-- In particular a parameter can be chosen over an extension of each
sufficiently large positive degree. -/
theorem parameters [Finite k] :
    ∃ n₀ : ℕ, ∀ n : ℕ, 0 < n → n₀ ≤ n → ∃ (E : Type u) (_ : Field E) (_ : Algebra k E)
      (_ : Finite E), Module.finrank k E = n ∧ Nonempty (S.A →ₐ[k] E) := by
  obtain ⟨n₀, h⟩ := S.points_large
  refine ⟨n₀, ?_⟩
  intro n hn hlarge
  let E := FiniteField.galoisExtension k n
  have : Finite E := Module.finite_of_finite k
  have eq : Module.finrank k E = n := FiniteField.finrank_galoisExtension k n hn.ne'
  exact ⟨E, inferInstance, inferInstance, inferInstance, eq, h E (eq.symm ▸ hlarge)⟩

end ComparisonSlice
end Langlands.Ngo.Nonstandard
