import Langlands.GroupScheme.KottwitzKillingDecompositionStatement
import Langlands.GroupScheme.KottwitzKillingCentralizersStatement
import Langlands.GroupScheme.InnerDerivedCoverStatement

/-! # Factor comparisons on simply connected inner forms -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
open GaloisCocycle KottwitzHilbert
open scoped Lie.FieldLie

/-- Compare a quasi-split simply connected group with an anisotropic inner
form, both mapping compatibly to ambient reductive groups. The comparisons
use the ambient Killing forms and their indices sum to the split rank of
the quasi-split group. -/
def KottwitzKillingCoversStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {L : Type u} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    {G H A B : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffineHom A.X.hom] [IsAffineHom B.X.hom]
    (f : A ⟶ G) (g : B ⟶ H),
    IsConnectedReductive G → IsConnectedReductive H →
    IsSimplyConnected A → IsSimplyConnected B → IsQuasiSplit A → IsAnisotropic B →
    Function.Injective (Lie.targetMapLinear f K) → Function.Injective (Lie.targetMapLinear g K) →
    ∀ (φ : LocalGroupIso G H (cover K L)) (ψ : LocalGroupIso A B (cover K L)),
    (∀ {U : Over (Spec (CommRingCat.of K))} (a : U ⟶ cover K L) (x : U ⟶ A.X),
      ψ.toFun a x ≫ g.hom.hom = φ.toFun a (x ≫ f.hom.hom)) →
    (∀ σ : L ≃ₐ[K] L, ∃ c : cover K L ⟶ A.X,
      ∀ {U : Over (Spec (CommRingCat.of K))} (a : U ⟶ cover K L) (x : U ⟶ A.X),
        ψ.toFun a ((a ≫ c) * x * (a ≫ c)⁻¹) = ψ.toFun (a ≫ arrow K L σ) x) →
    ∃ (I : Type u) (_ : Fintype I) (C D : I → GroupScheme (Spec (CommRingCat.of K)))
      (_ : ∀ t, IsAffineHom (C t).X.hom) (_ : ∀ t, IsAffineHom (D t).X.hom)
      (l : pi C ≅ A) (s : pi D ≅ B) (r : I → ℕ),
      splitRank A = ↑(∑ t, r t) ∧
      ∀ t, let i := Lie.targetMapLinear (piFactorInclusionHom C t ≫ l.hom ≫ f) K
           let j := Lie.targetMapLinear (piFactorInclusionHom D t ≫ s.hom ≫ g) K
           TraceDecomposition (r t)
             (fun x => killingForm K (Additive (lieKernel G K)) (i x) (i x))
             (fun y => killingForm K (Additive (lieKernel H K)) (j y) (j y))

/-- The simply connected factor comparisons suffice for the local
decomposition of the full Killing forms of reductive inner pairs. -/
def KottwitzKillingCoversReductionStatement : Prop :=
  KottwitzKillingCoversStatement.{u} → KottwitzKillingDecompositionStatement.{u}

end Langlands.GroupScheme
