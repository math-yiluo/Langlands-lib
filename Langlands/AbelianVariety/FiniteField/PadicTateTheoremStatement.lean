import Langlands.AbelianVariety.FiniteField.Hom
import Langlands.Geometry.FormalGroup.DieudonneStatement
import WeilConjectures.AlgebraicGeometry.GroupScheme.Defs

/-! # The Tate comparison at the characteristic -/

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace Langlands.AbelianVariety

variable {k : Type u} [Field k]
variable (p : ℕ) [Fact p.Prime]

/-- The p-divisible group of `A`, with its levels identified over `k` with the actual
scheme-theoretic kernels of multiplication by `p^n` and included into `A`. -/
structure PTorsionTower (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A] where
  group : PDivisibleGroup (CommRingCat.of k) p
  inclusion : ∀ n : ℕ, group.inclusions.obj n ⟶ commGroupScheme A
  levelIso : ∀ n : ℕ, (group.inclusions.obj n).X ≅ torsionSubgroupScheme A (p ^ n)
  inclusion_eq : ∀ n : ℕ, (inclusion n).toMul.hom.hom =
    (levelIso n).hom ≫ torsionSubgroupScheme.ι A (p ^ n)
  naturality : ∀ {m n : ℕ} (i : m ⟶ n), group.inclusions.map i ≫ inclusion n = inclusion m
  height : group.HasHeight (2 * IsAbelianVariety.dim A)

variable {p}

/-- The integral comparison is the linear extension of the contravariant map obtained by
restricting an abelian-variety homomorphism to every p-power torsion kernel. -/
def PadicTateComparison [CharP k p] [PerfectRing k p] (D : DieudonneRealization p k)
    {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
    [IsAbelianVariety A] [IsAbelianVariety B] (T_A : PTorsionTower p A)
    (T_B : PTorsionTower p B) : Prop :=
  ∃ e : (ℤ_[p] ⊗[ℤ] Hom A B) ≃ₗ[ℤ_[p]] (D.obj T_B.group).Hom (D.obj T_A.group),
    ∀ f : Hom A B, ∃ fTower : T_A.group ⟶ T_B.group,
      (∀ n : ℕ, fTower.app n ≫ T_B.inclusion n = T_A.inclusion n ≫ f) ∧
      e (1 ⊗ₜ[ℤ] f) = D.mapHom T_A.group T_B.group fTower

/-- Over a finite field, the p-power torsion towers exist and the integral Tate map at p
into the Dieudonné Hom is an isomorphism, in particular injective. -/
def PadicTateTheoremStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [Finite k],
    (∀ (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A], Nonempty (PTorsionTower p A)) ∧
    ∀ (D : DieudonneRealization p k) (A B : Over (Spec (.of k))) [GrpObj A] [GrpObj B]
      [IsAbelianVariety A] [IsAbelianVariety B] (T_A : PTorsionTower p A)
      (T_B : PTorsionTower p B), PadicTateComparison D T_A T_B

end Langlands.AbelianVariety
