import Langlands.AlgebraicGeometry.IncidenceProjection
import Mathlib.RingTheory.Ideal.GoingUp

/-! # Integral morphisms preserve strict generalizations -/

open AlgebraicGeometry CategoryTheory

universe u

namespace Langlands.AlgebraicGeometry

private lemma primeIdealOf_lt_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (p q : U) : hU.primeIdealOf p < hU.primeIdealOf q ↔ q.1 < p.1 := by
  have le_iff (s t : U) : hU.primeIdealOf s ≤ hU.primeIdealOf t ↔ t.1 ≤ s.1 := by
    rw [PrimeSpectrum.le_iff_specializes, Scheme.le_iff_specializes]
    exact hU.isoSpec.hom.isOpenEmbedding.isInducing.specializes_iff.trans
      (subtype_specializes_iff s t)
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, le_iff, le_iff]

/-- An integral morphism is strictly monotone for the specialization order. -/
theorem strictMono_of_isIntegralHom {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIntegralHom g] :
    StrictMono g := by
  intro a b hab
  obtain ⟨U, hU, ha, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (g a))
  have hV := hU.preimage g
  have hb : b ∈ g ⁻¹ᵁ U := (Scheme.le_iff_specializes.mp hab.le).mem_open (g ⁻¹ᵁ U).isOpen ha
  have hlt := (primeIdealOf_lt_iff hV ⟨b, hb⟩ ⟨a, ha⟩).mpr hab
  apply (primeIdealOf_lt_iff hU ⟨g b, hb⟩ ⟨g a, ha⟩).mp
  rw [← IsAffineOpen.comap_primeIdealOf_appLE U hU _ hV le_rfl hb,
    ← IsAffineOpen.comap_primeIdealOf_appLE U hU _ hV le_rfl (x := a) ha,
    Scheme.Hom.appLE_eq_app]
  let := (g.app U).hom.toAlgebra
  have : Algebra.IsIntegral Γ(Y, U) Γ(X, g ⁻¹ᵁ U) :=
    algebraMap_isIntegral_iff.mp (g.isIntegral_app U hU)
  exact Ideal.IsIntegral.under_lt_under (R := Γ(Y, U))
    ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt)

/-- Coheight cannot decrease under an integral morphism. -/
theorem integralCoheight : IntegralCoheightStatement.{u} := by
  intro X Y g _ x
  exact Order.coheight_le_coheight_apply_of_strictMono g (strictMono_of_isIntegralHom g) x

end Langlands.AlgebraicGeometry
