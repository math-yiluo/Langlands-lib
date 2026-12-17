import Langlands.AlgebraicGeometry.SimultaneousNormalization
import Langlands.AlgebraicGeometry.SchemeFiberGeometry
import Langlands.AlgebraicGeometry.Picard.NilpotentUnitReduction
import Langlands.AlgebraicGeometry.Picard.RigidifiedLineBundleTensor
import Langlands.AlgebraicGeometry.Modules.UnitAutomorphisms
import Langlands.AlgebraicGeometry.Modules.PullbackTensorProof
import Mathlib.Topology.Sheaves.Abelian

/-! # The kernel of Picard pullback to a normalized curve -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.AlgebraicGeometry

open Picard Picard.NilpotentUnitReduction

namespace NormalizationUnits

variable {Y Z : Scheme.{u}} (ξ : Z ⟶ Y)

/-- The map on Zariski sheaves of units induced by pullback of functions. -/
def inclusion :
    unitsSheaf Y.presheaf Y.sheaf.property ⟶
      unitsSheaf ((TopologicalSpace.Opens.map ξ.base).op ⋙ Z.presheaf)
        (TopCat.Sheaf.pushforward_sheaf_of_sheaf ξ.base Z.sheaf.property) :=
  unitsSheafMap ξ.c _ _

/-- Global sections after forming the quotient in abelian sheaves. -/
abbrev Sections := (cokernel (inclusion ξ)).obj.obj (op ⊤)

/-- The trivial line with frame on `Z` multiplied by `v`. -/
def withUnit (v : Γ(Z, ⊤)ˣ) : RigidifiedLineBundle ξ :=
  RigidifiedLineBundle.ofLineBundle (LineBundle.trivial Y)
    ((Langlands.Scheme.Modules.unitAut _ v).asIso ≪≫
      (Langlands.Scheme.Modules.pullbackUnitIso ξ).symm)

/-- The section is locally given by the unit comparing the chosen frame with
one pulled back from the curve. -/
def Describes (L : RigidifiedLineBundle ξ) (s : Sections ξ) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ ∃ v : Γ(Z, ξ ⁻¹ᵁ U)ˣ,
    (cokernel.π (inclusion ξ)).hom.app (op U) (Additive.ofMul v) =
      (cokernel (inclusion ξ)).obj.map (homOfLE (show U ≤ ⊤ from le_top)).op s ∧
    Nonempty ((RigidifiedLineBundle.pullback U.ι (ξ ⁻¹ᵁ U).ι (morphismRestrict_ι ξ U)).obj L ≅
      withUnit (ξ ∣_ U) (Units.map (ξ ⁻¹ᵁ U).topIso.inv.hom.toMonoidHom v))

/-- Tensor of lines with their specified frames. -/
abbrev tensor {Y Z : Scheme.{u}} {f : Z ⟶ Y} (L M : RigidifiedLineBundle f) :=
  RigidifiedLineBundle.tensor (@Langlands.Scheme.Modules.pullbackTensorComparisonIsIso.{u}) L M

end NormalizationUnits

open NormalizationUnits

/-- Ngô §5.1, p. 90. Pullback is essentially surjective. Global quotient
sections classify lines with frame on the normalization, with tensor as addition. -/
def NormalizationUnitsStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (Y Z : Scheme.{u})
    (y : Y ⟶ Spec (CommRingCat.of k)) (_ : StacksIsProjective y) [IsReduced Y]
    (_ : SchemeFiberGeometry.HasPureDimension Y 1) (ξ : Z ⟶ Y),
    IsCurveNormalization ξ →
    Mono (inclusion ξ) ∧
    (∀ M : LineBundle Z, ∃ L : LineBundle Y, Nonempty ((LineBundle.pullback ξ).obj L ≅ M)) ∧
    ∃ c : RigidifiedLineBundle ξ → Sections ξ,
      (∀ L, Describes ξ L (c L)) ∧ Function.Surjective c ∧
      (∀ L M, c L = c M ↔ Nonempty (L ≅ M)) ∧
      (∀ L M, c (tensor L M) = c L + c M)

end Langlands.AlgebraicGeometry
