import Langlands.AlgebraicGeometry.FibrewiseNormalizationDefect

/-!
# Field extension invariance of the fibrewise normalization defect

The fibrewise equivariant normalization defect of a morphism locally of finite type and
quasi-compact does not change when the algebraically closed field of the geometric point is
enlarged.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

/-- Let `f : Y ⟶ U` be locally of finite type and quasi-compact, with an action `ρ` of a finite
group `Γ` over `U`, and let `κ` be an action of `Γ` on a finitely generated free `ℤ`-module.
For algebraically closed fields `K` and `K'`, a geometric point `a : Spec K ⟶ U` and a morphism
`e : Spec K' ⟶ Spec K`, the fibrewise equivariant normalization defect of `f` at `e ≫ a` equals
the defect at `a`. -/
def FibrewiseDefectExtensionInvariantStatement : Prop :=
  ∀ (U Y : Scheme.{u}) (f : Y ⟶ U) [LocallyOfFiniteType f] [QuasiCompact f]
    (Γ : Type v) [Group Γ] [Finite Γ] (ρ : Γ →* Aut (Over.mk f))
    (L : Type w) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (κ : Γ →* (L ≃ₗ[ℤ] L))
    (K K' : Type u) [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K']
    (a : Spec (CommRingCat.of K) ⟶ U) (e : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K)),
    fibrewiseNormalizationDefect f ρ κ K' (e ≫ a) = fibrewiseNormalizationDefect f ρ κ K a

end Langlands.AlgebraicGeometry
