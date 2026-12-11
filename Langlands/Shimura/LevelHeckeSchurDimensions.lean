import Langlands.Shimura.LevelHeckeIrreducible
import Langlands.Representation.Smooth.Definitions
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic

/-! # Hecke Hom dimensions for irreducible representations

At a compact open level, the fixed vectors of two irreducible admissible representations
over an algebraically closed field of characteristic zero have a one-dimensional Hecke Hom
space when the representations are equivalent and the source has nonzero fixed vectors.
The Hom space is zero when the representations are inequivalent.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

variable {k G V W : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (J : CompactOpenLevel G) (π : Representation k G V) (τ : Representation k G W)

local notation "H" => LevelHeckeAlgebra k J.subgroup
local notation "P" => fixedVectors π J.subgroup
local notation "Q" => fixedVectors τ J.subgroup

/-- Schur's dimension formula at compact open level `J` for a source with nonzero fixed
vectors. Both representations are irreducible and admissible. -/
def FixedVectorsHeckeHomDimensionStatement : Prop :=
  have := ‹IsTopologicalGroup G›;
  have := ‹IsAlgClosed k›;
  have := ‹CharZero k›;
  IsAdmissible π → IsAdmissible τ → π.IsIrreducible → τ.IsIrreducible → P ≠ ⊥ →
    (Nonempty (π.Equiv τ) → Module.finrank k (P →ₗ[H] Q) = 1) ∧
    (¬ Nonempty (π.Equiv τ) → Module.finrank k (P →ₗ[H] Q) = 0)

theorem fixedVectorsHeckeHomDimension : FixedVectorsHeckeHomDimensionStatement J π τ := by
  intro hπ hτ hπi hτi hP
  have : π.IsIrreducible := hπi
  have : τ.IsIrreducible := hτi
  have : IsSimpleModule H P := isSimpleModule_fixedVectors J π hπ.1 hπi hP
  have : Module.Finite k P := hπ.2 J.openSubgroup
  constructor
  · rintro ⟨e⟩
    let eJ : P ≃ₗ[H] Q :=
      { toFun := fixedVectorsEquiv e J.subgroup
        invFun := (fixedVectorsEquiv e J.subgroup).symm
        left_inv := (fixedVectorsEquiv e J.subgroup).left_inv
        right_inv := (fixedVectorsEquiv e J.subgroup).right_inv
        map_add' := (fixedVectorsEquiv e J.subgroup).map_add
        map_smul' := fun a v =>
          fixedVectorsMap_heckeAct e.toIntertwiningMap J.subgroup J.subgroup a v }
    let postcompose : Module.End H P ≃ₗ[k] (P →ₗ[H] Q) :=
      { __ := (LinearEquiv.refl H P).arrowCongrAddEquiv eJ
        map_smul' a f := by
          apply LinearMap.ext
          intro x
          simp only [LinearMap.smul_apply, RingHom.id_apply]
          exact (eJ.restrictScalars k).map_smul a (f x) }
    let scalar : k ≃ₗ[k] Module.End H P :=
      LinearEquiv.ofBijective (Algebra.linearMap k (Module.End H P))
        (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k)
    rw [← (scalar.trans postcompose).finrank_eq, Module.finrank_self]
  · intro hne
    have hzero (f : P →ₗ[H] Q) : f = 0 := by
      by_cases hQ : Q = ⊥
      · have : Subsingleton Q := Submodule.subsingleton_iff_eq_bot.mpr hQ
        apply LinearMap.ext
        intro x
        exact Subsingleton.elim _ _
      · have : IsSimpleModule H Q := isSimpleModule_fixedVectors J τ hτ.1 hτi hQ
        by_contra hf
        exact hne (equiv_of_fixedVectors_equiv J π τ hπ.1 hτ.1 hP
          (LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)))
    have : Subsingleton (P →ₗ[H] Q) := ⟨fun f g => (hzero f).trans (hzero g).symm⟩
    exact Module.finrank_zero_of_subsingleton

end Langlands.Shimura.LevelHecke
