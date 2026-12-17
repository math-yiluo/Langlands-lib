import Langlands.Geometry.Perverse.WeilWeights
import WeilConjectures.WeilSheaf.DerivedHomConstructible
import WeilConjectures.WeilSheaf.VerdierExchange
import WeilConjectures.WeilSheaf.Tensor

/-! # Tensor products, internal Hom and Verdier duality for Weil complexes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]

/-- Derived tensor product with its Weil structure. -/
def weilTensor (K M : WeilComplex k ℓ X) : WeilComplex k ℓ X :=
  (WeilComplex.nativeConstructibleTensor k ℓ X).obj (K, M)

/-- Derived internal Hom with its Weil structure. -/
def weilHom (K M : WeilComplex k ℓ X) : WeilComplex k ℓ X :=
  ⟨(ProEtaleWeilSheaf.derivedHom k ℓ X M.obj).obj (op K.obj),
    WeilComplex.objectProperty_derivedHom K M⟩

/-- A triangulated model for tensoring with a fixed factor, its relation to Verdier
duality and its value on sheaves when the first factor is lisse. -/
def WeilTensorStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))],
    (∀ K M : WeilComplex k ℓ X,
      Nonempty (weilTensor K M ≅ weilTensor M K) ∧
      Nonempty (weilDual (weilTensor K M) ≅ weilHom K (weilDual M))) ∧
    (∀ M : WeilComplex k ℓ X, ∃ Φ : WeilComplex k ℓ X ⥤ WeilComplex k ℓ X,
      ∃ _ : Φ.CommShift ℤ, Φ.IsTriangulated ∧
        ∀ K, Nonempty (Φ.obj K ≅ weilTensor K M)) ∧
    ∀ (F G : WeilSheaf k ℓ X) (hF : F.IsLisse),
      Nonempty (weilTensor (WeilSheaf.toComplex.obj F) (WeilSheaf.toComplex.obj G) ≅
        WeilSheaf.toComplex.obj (F.tensorObj G hF))

end Langlands.Geometry.Perverse
