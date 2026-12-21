import Langlands.Geometry.Perverse.ArithmeticWeights
import WeilConjectures.WeilSheaf.VerdierDualLocalization

/-! # Normalized self-duality of the constant complex in the support theorem -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

/-- Verdier duality over the finite field in dimension `N`. We retain the
dual of the constant rank-one sheaf in the lisse duality formula. -/
def ConstantSelfDual {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (M : Over (Spec (.of k))) [LocallyOfFiniteType M.hom]
    [QuasiCompact M.hom] [IsSeparated M.hom] (N : ℕ) : Prop :=
  letI : LocallyOfFiniteType (M.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType M.hom›
  letI : QuasiCompact (M.left ↘ Spec (.of k)) := ‹QuasiCompact M.hom›
  letI : IsSeparated (M.left ↘ Spec (.of k)) := ‹IsSeparated M.hom›
  let C := WeilSheaf.adicConstant k ℓ M.left
  let h := WeilSheaf.isLisse_adicConstant k ℓ M.left
  let L := (WeilSheaf.tateTwistSheaf k ℓ M.left N).tensorObj C
    (WeilSheaf.isLisse_tateTwistSheaf k ℓ M.left N)
  Nonempty (weilDual (WeilSheaf.toComplex.obj C) ≅
    (WeilSheaf.toComplex.obj ((C.dual h).tensorObj L h.dual))⟦(2 * N : ℤ)⟧)

/-- Smoothness suffices for normalized constant self-duality. Self-duality
alone gives arithmetic purity, including on a singular source. -/
def ConstantSelfDualityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (M : Over (Spec (.of k))) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom]
    [IsSeparated M.hom] (N : ℕ),
    (SmoothOfRelativeDimension N M.hom → ConstantSelfDual ℓ M N) ∧
    (ConstantSelfDual ℓ M N → ∀ ι : PadicAlgCl ℓ →+* ℂ, ArithmeticPure ι 0 M (𝟙_ (Db ℓ M.left)))

end Langlands.Ngo.Support
