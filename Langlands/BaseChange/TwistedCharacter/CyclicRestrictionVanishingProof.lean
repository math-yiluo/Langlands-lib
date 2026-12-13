import Langlands.BaseChange.TwistedCharacter.CyclicRestrictionVanishing
import Langlands.BaseChange.TwistedCharacter.CyclicCommutant
import Langlands.BaseChange.PseudoCoefficient
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple

/-! # The twisted distribution of a reducible restriction -/

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis SemidirectProduct

universe uG uV

/-- The generator trace vanishes when restriction from a cyclic extension is reducible. -/
theorem cyclicRestrictionVanishing (G : Type uG) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] :
    CyclicRestrictionVanishing.{uG,uV} G := by
  intro d hd ψ V _ _ ρ π hirr hred hπ μ _
  let N := (rightHom : G ⋊[ψ] CyclicComponent d →* CyclicComponent d).ker
  let t : G ⋊[ψ] CyclicComponent d := inr (cyclicGenerator d)
  have hgen : CyclicCommutant.GeneratesModulo N t := by
    intro g
    refine ⟨inl g.left, rightHom_inl _, g.right.toAdd.val, ?_⟩
    have he : cyclicGenerator d ^ g.right.toAdd.val = g.right := by
      apply Multiplicative.toAdd.injective
      simp [cyclicGenerator, toAdd_pow, nsmul_eq_mul]
    unfold t
    rw [← map_pow, he, inl_left_mul_inr_right]
  have ht : t ^ d = 1 := by
    have he : cyclicGenerator d ^ d = 1 := by
      apply Multiplicative.toAdd.injective
      simp [cyclicGenerator, toAdd_pow, nsmul_eq_mul]
    unfold t
    rw [← map_pow, he, map_one]
  have hred' : ¬ Representation.IsIrreducible (ρ.comp N.subtype) := by
    unfold N
    rw [← range_inl_eq_ker_rightHom]
    intro h
    apply hred
    let i := (inl : G →* G ⋊[ψ] CyclicComponent d)
    exact Induction.isIrreducible_comp_of_surjective (ρ.comp i.range.subtype) i.rangeRestrict
      i.rangeRestrict_surjective h
  obtain ⟨e, z, hz, he, he'⟩ := CyclicCommutant.exists_equiv ρ N t hgen (NeZero.pos d) ht hirr hred'
  have heπ : ∀ g v, e (π g v) = π g (e v) := fun g => he (inl g) (rightHom_inl _)
  have heA : ∀ v, e ((z • ρ t) v) = ρ t (e v) := by
    intro v
    rw [LinearMap.smul_apply, map_smul, he']
  have heq := twistedDistribution_eq_of_equivariant μ π hπ π hπ (z • ρ t) (ρ t) e heπ heA
  rw [twistedDistribution_smul] at heq
  exact (smul_eq_zero.mp (show (z - 1) • twistedDistribution μ π hπ (ρ t) = 0 by
    rw [sub_smul, one_smul, heq, sub_self])).resolve_left (sub_ne_zero.mpr hz)

end Langlands.BaseChange
