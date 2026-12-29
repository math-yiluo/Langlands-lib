import Langlands.Representation.Compact.NormalizedAverage
import Langlands.Representation.Jacquet.Coinvariants
import Langlands.Representation.Smooth.FixedVectors.Definitions

/-! # Invariants and coinvariants for compact subgroups of invertible pro-order -/

noncomputable section
namespace Langlands.Compact

universe u v w z

variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {V : Type w} [AddCommGroup V] [Module k V]
  {W : Type z} [AddCommGroup W] [Module k W]
  (ρ : Representation k G V) (hρ : IsSmooth ρ) (A : Subgroup G)
  (hc : IsCompact (A : Set G)) (ha : InvertibleProOrder k A)

/-- The quotient map on fixed vectors is an isomorphism, with inverse induced by averaging. -/
def fixedVectorsCoinvariantsEquiv : fixedVectors ρ A ≃ₗ[k] Jacquet.Coinvariants ρ A where
  toLinearMap := (Jacquet.mk ρ A).comp (fixedVectors ρ A).subtype
  invFun := Jacquet.lift ρ A (normalizedAverage_isProj ρ hρ A hc ha).codRestrict fun a =>
    LinearMap.ext fun x => Subtype.ext (normalizedAverage_apply ρ hρ A hc ha a.property x)
  left_inv x := (normalizedAverage_isProj ρ hρ A hc ha).codRestrict_apply_cod x
  right_inv y := by
    obtain ⟨x, rfl⟩ := Jacquet.mk_surjective ρ A y
    exact map_normalizedAverage_const ρ hρ A hc ha (Jacquet.mk ρ A) x (Jacquet.mk ρ A x)
      fun g hg => Jacquet.mk_apply_subgroup ρ A ⟨g, hg⟩ x

@[simp] theorem fixedVectorsCoinvariantsEquiv_apply (x : fixedVectors ρ A) :
    fixedVectorsCoinvariantsEquiv ρ hρ A hc ha x = Jacquet.mk ρ A x := rfl

@[simp] theorem fixedVectorsCoinvariantsEquiv_symm_mk (x : V) :
    ((fixedVectorsCoinvariantsEquiv ρ hρ A hc ha).symm (Jacquet.mk ρ A x) : V) =
      normalizedAverage ρ hρ A hc ha x := rfl

/-- Naturality for ambient intertwiners, with the map on coinvariants obtained by restriction. -/
theorem fixedVectorsCoinvariantsEquiv_natural (σ : Representation k G W) (hσ : IsSmooth σ)
    (f : ρ.IntertwiningMap σ) (x : fixedVectors ρ A) :
    Representation.Coinvariants.map _ _ (Jacquet.restrictMap f A)
        (fixedVectorsCoinvariantsEquiv ρ hρ A hc ha x) =
      fixedVectorsCoinvariantsEquiv σ hσ A hc ha (fixedVectorsMap f A x) := rfl

/-- A vector averages to zero exactly when its coinvariant class vanishes. -/
theorem normalizedAverage_eq_zero_iff (x : V) :
    normalizedAverage ρ hρ A hc ha x = 0 ↔ Jacquet.mk ρ A x = 0 := by
  let e := (fixedVectorsCoinvariantsEquiv ρ hρ A hc ha).symm
  have h : e (Jacquet.mk ρ A x) = e 0 ↔ Jacquet.mk ρ A x = 0 := e.injective.eq_iff
  rw [map_zero, Subtype.ext_iff] at h
  exact h

/-- The kernel is the span of the differences `ρ a x - x` for `a ∈ A`. -/
theorem ker_normalizedAverage :
    LinearMap.ker (normalizedAverage ρ hρ A hc ha) = Jacquet.relations ρ A := by
  ext x
  exact (normalizedAverage_eq_zero_iff ρ hρ A hc ha x).trans (Jacquet.mk_eq_zero ρ A x)

include hρ hc ha in
/-- Fixed vectors and the coinvariant relations split the representation space. -/
theorem isCompl_fixedVectors_relations :
    IsCompl (fixedVectors ρ A) (Jacquet.relations ρ A) := by
  rw [← ker_normalizedAverage ρ hρ A hc ha]
  exact (normalizedAverage_isProj ρ hρ A hc ha).isCompl

end Langlands.Compact
