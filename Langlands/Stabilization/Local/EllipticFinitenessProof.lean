import Langlands.Stabilization.Local.SplittingFinitenessProof
import Langlands.Stabilization.Local.DualTorsion
import Langlands.Stabilization.Local.EllipticNorm
import Langlands.Stabilization.Local.FiniteRestrictionFibres

/-! # Finiteness of elliptic twisted parameters with bounded ramification -/

namespace Langlands.Stabilization.Local.EllipticFiniteness

open TwistedTerms WeilLocalization SplittingFiniteness ClassFieldTheory.Global

universe u i x y

theorem finiteness : Statement.{u,i,x,y} := by
  intro c F _ _ Ω _ _ _ h S E D θ hθ σ hσ hell V a X
  obtain ⟨m, hm, ht⟩ := hθ.exists_pow_eq_one
  have hn : 0 < Fintype.card (E ≃ₐ[F] E) * m := Nat.mul_pos Fintype.card_pos hm
  have hq : Function.Surjective (projection S E) :=
    (RelativeWeilGroup.projection_surjective c F E).comp (WeilAbelianization.level_surjective S E)
  have hf := (SplittingFiniteness.finiteness S E D θ σ hσ V a).1
  have hcov := hf.biUnion
    (t := fun χ => {z : H10 (terms D θ σ hσ) (projection S E) | character z = χ}) (by
      rintro _ ⟨z, _, rfl⟩
      exact finite_fibre _ _ hq (norm_lift D θ σ hσ hell ht) (first_root D θ _ hn)
        (first_torsion D θ _ hn) (second_torsion D _ hn) z.val)
  apply Set.Finite.of_finite_image _ Subtype.val_injective.injOn
  refine hcov.subset ?_
  rintro _ ⟨z, hz, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨_, ⟨z, hz, rfl⟩, rfl⟩

end Langlands.Stabilization.Local.EllipticFiniteness
